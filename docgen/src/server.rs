//! Hardened, pure-`std` local HTTP/1.1 static file server (`felix-docgen serve`)
//! for previewing generated sites and backing local reverse proxies/tunnels
//! (such as `cloudflared` or Caddy).
//!
//! Security properties:
//! - Strictly read-only (`GET` and `HEAD` only)
//! - Canonical root confinement (blocks `..`, backslashes, NUL bytes, symlink escape)
//! - Bounded concurrent worker threads (`MAX_CONCURRENT_CONNS = 64`)
//! - Bounded request header size (`MAX_HEADER_BYTES = 16 KiB`) and tight I/O timeouts
//! - Defensive HTTP response headers (`CSP`, `X-Frame-Options`, `nosniff`, `Referrer-Policy`)

use std::fs::{self, File};
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::Duration;

const MAX_CONCURRENT_CONNS: usize = 64;
const MAX_HEADER_BYTES: u64 = 16 * 1024;
const MAX_REQUEST_LINE_BYTES: usize = 4096;
const MAX_HEADER_LINES: usize = 100;

struct ConnGuard(Arc<AtomicUsize>);

impl Drop for ConnGuard {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::AcqRel);
    }
}

pub fn serve_directory(root: &Path, bind: &str, port: u16) -> Result<(), String> {
    let canon_root = fs::canonicalize(root)
        .map_err(|e| format!("cannot open site directory {}: {e}", root.display()))?;
    if !canon_root.is_dir() {
        return Err(format!("not a directory: {}", root.display()));
    }
    let addr = format!("{bind}:{port}");
    let listener = TcpListener::bind(&addr)
        .map_err(|e| format!("failed to bind {addr}: {e}"))?;
    let actual_addr = listener
        .local_addr()
        .map(|a| a.to_string())
        .unwrap_or(addr);
    println!(
        "Serving {} at http://{actual_addr}/  (Ctrl+C to stop)",
        canon_root.display()
    );
    let root_arc = Arc::new(canon_root);
    let active = Arc::new(AtomicUsize::new(0));
    for incoming in listener.incoming() {
        let Ok(mut stream) = incoming else {
            continue;
        };
        let prev = active.fetch_add(1, Ordering::AcqRel);
        if prev >= MAX_CONCURRENT_CONNS {
            active.fetch_sub(1, Ordering::AcqRel);
            let _ = stream.set_write_timeout(Some(Duration::from_secs(2)));
            let _ = send_status(&mut stream, "503 Service Unavailable", "Too Many Requests");
            continue;
        }
        let guard = ConnGuard(Arc::clone(&active));
        let r = Arc::clone(&root_arc);
        if thread::Builder::new()
            .name("felix-docgen-http".into())
            .spawn(move || {
                let _guard = guard;
                let _ = handle_client(stream, &r);
            })
            .is_err()
        {
            // `guard` drops automatically and decrements `active`.
        }
    }
    Ok(())
}

fn handle_client(mut stream: TcpStream, root: &Path) -> std::io::Result<()> {
    let _ = stream.set_read_timeout(Some(Duration::from_secs(8)));
    let _ = stream.set_write_timeout(Some(Duration::from_secs(25)));
    let limited = stream.try_clone()?.take(MAX_HEADER_BYTES);
    let mut reader = BufReader::new(limited);

    let mut request_line = String::new();
    let first_len = reader.read_line(&mut request_line)?;
    if first_len == 0 {
        return Ok(());
    }
    if first_len > MAX_REQUEST_LINE_BYTES || !request_line.ends_with('\n') {
        return send_status(&mut stream, "414 URI Too Long", "Request Line Too Long");
    }

    let mut header_count = 0usize;
    let mut line = String::new();
    loop {
        line.clear();
        let n = reader.read_line(&mut line)?;
        if n == 0 {
            if reader.get_ref().limit() == 0 {
                return send_status(
                    &mut stream,
                    "431 Request Header Fields Too Large",
                    "Headers Too Large",
                );
            }
            break;
        }
        if line == "\r\n" || line == "\n" {
            break;
        }
        header_count += 1;
        if header_count > MAX_HEADER_LINES {
            return send_status(
                &mut stream,
                "431 Request Header Fields Too Large",
                "Too Many Headers",
            );
        }
    }

    let mut parts = request_line.split_whitespace();
    let method = parts.next().unwrap_or("");
    let raw_target = parts.next().unwrap_or("/");
    if method != "GET" && method != "HEAD" {
        return send_status(&mut stream, "405 Method Not Allowed", "Method Not Allowed");
    }

    let path_only = raw_target.split(['?', '#']).next().unwrap_or("/");
    let Some(decoded) = percent_decode(path_only) else {
        return send_status(&mut stream, "400 Bad Request", "Bad Request");
    };
    let Some(target_file) = resolve_safe_path(root, &decoded) else {
        return send_status(&mut stream, "404 Not Found", "Not Found");
    };

    let mut file = match File::open(&target_file) {
        Ok(f) => f,
        Err(_) => return send_status(&mut stream, "404 Not Found", "Not Found"),
    };
    let meta = file.metadata()?;
    if !meta.is_file() {
        return send_status(&mut stream, "404 Not Found", "Not Found");
    }
    let mime = content_type_for(&target_file);
    let cache_ctrl = if target_file
        .extension()
        .and_then(|e| e.to_str())
        .is_some_and(|e| matches!(e, "json" | "css" | "js"))
    {
        "public, max-age=300"
    } else {
        "no-cache"
    };
    let header = format!(
        "HTTP/1.1 200 OK\r\n\
         Content-Type: {mime}\r\n\
         Content-Length: {}\r\n\
         Cache-Control: {cache_ctrl}\r\n\
         X-Content-Type-Options: nosniff\r\n\
         X-Frame-Options: DENY\r\n\
         Referrer-Policy: no-referrer\r\n\
         Permissions-Policy: camera=(), microphone=(), geolocation=()\r\n\
         Content-Security-Policy: default-src 'self'; script-src 'self'; style-src 'self' 'unsafe-inline'; img-src 'self' data:; object-src 'none'; base-uri 'self'; frame-ancestors 'none'\r\n\
         Connection: close\r\n\r\n",
        meta.len()
    );
    stream.write_all(header.as_bytes())?;
    if method == "GET" {
        let mut buf = [0u8; 32 * 1024];
        loop {
            let n = file.read(&mut buf)?;
            if n == 0 {
                break;
            }
            stream.write_all(&buf[..n])?;
        }
    }
    stream.flush()
}

fn send_status(stream: &mut TcpStream, status: &str, body: &str) -> std::io::Result<()> {
    let resp = format!(
        "HTTP/1.1 {status}\r\n\
         Content-Type: text/plain; charset=utf-8\r\n\
         Content-Length: {}\r\n\
         X-Content-Type-Options: nosniff\r\n\
         Connection: close\r\n\r\n{body}",
        body.len()
    );
    stream.write_all(resp.as_bytes())?;
    stream.flush()
}

fn percent_decode(input: &str) -> Option<String> {
    let bytes = input.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'%' {
            let hi = hex_val(*bytes.get(i + 1)?)?;
            let lo = hex_val(*bytes.get(i + 2)?)?;
            out.push((hi << 4) | lo);
            i += 3;
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    if out.contains(&0) {
        return None;
    }
    String::from_utf8(out).ok()
}

fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

fn resolve_safe_path(root: &Path, url_path: &str) -> Option<PathBuf> {
    if url_path.contains('\\') {
        return None;
    }
    let trimmed = url_path.trim_start_matches('/');
    let mut rel = PathBuf::new();
    for seg in trimmed.split('/') {
        if seg.is_empty() || seg == "." {
            continue;
        }
        if seg == ".." {
            return None;
        }
        rel.push(seg);
    }
    for comp in rel.components() {
        if !matches!(comp, Component::Normal(_)) {
            return None;
        }
    }
    let candidate = if rel.as_os_str().is_empty() {
        root.join("index.html")
    } else {
        root.join(&rel)
    };
    let try_paths = [
        candidate.clone(),
        candidate.join("index.html"),
        candidate.with_extension("html"),
    ];
    for p in try_paths {
        if let Ok(canon) = fs::canonicalize(&p) {
            if canon.starts_with(root) && canon.is_file() {
                return Some(canon);
            }
        }
    }
    None
}

fn content_type_for(path: &Path) -> &'static str {
    match path
        .extension()
        .and_then(|e| e.to_str())
        .map(|s| s.to_ascii_lowercase())
        .as_deref()
    {
        Some("html" | "htm") => "text/html; charset=utf-8",
        Some("json") => "application/json; charset=utf-8",
        Some("css") => "text/css; charset=utf-8",
        Some("js" | "mjs") => "application/javascript; charset=utf-8",
        Some("svg") => "image/svg+xml",
        Some("png") => "image/png",
        Some("jpg" | "jpeg") => "image/jpeg",
        Some("ico") => "image/x-icon",
        Some("txt" | "tsv" | "tex") => "text/plain; charset=utf-8",
        _ => "application/octet-stream",
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn blocks_path_traversal() {
        let dir = std::env::temp_dir().join(format!("felix_docgen_srv_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        fs::write(dir.join("index.html"), "ok").unwrap();
        let canon = fs::canonicalize(&dir).unwrap();
        assert!(resolve_safe_path(&canon, "/").is_some());
        assert!(resolve_safe_path(&canon, "/../etc/passwd").is_none());
        assert!(resolve_safe_path(&canon, "/sub/../../secret").is_none());
        let _ = fs::remove_dir_all(&dir);
    }
}
