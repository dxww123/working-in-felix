//! Fingerprint actual source bytes even in offline snapshots without Git.
#[cfg(not(feature = "guidance"))]
fn main() {}

#[cfg(feature = "guidance")]
fn main() -> std::io::Result<()> {
    use felix_store::{ContentHash, Sha256};
    use std::{fs, path::Path};

    // Only skip external test modules explicitly gated in their parent.
    // The parent itself stays in the digest, including all cfg declarations.
    // Unrecognized layouts (and inline tests) conservatively stay fingerprinted.
    fn test_modules(parent: &str) -> Vec<&str> {
        parent
            .lines()
            .zip(parent.lines().skip(1))
            .filter_map(|(attr, decl)| {
                if !matches!(
                    attr,
                    "#[cfg(test)]" | "#[cfg(all(test, feature = \"guidance\"))]"
                ) {
                    return None;
                }
                let decl = decl.strip_prefix("pub(crate) ").unwrap_or(decl);
                decl.strip_prefix("mod ")?.strip_suffix(';')
            })
            .collect()
    }

    fn collect(root: &Path, dir: &Path, files: &mut Vec<String>) -> std::io::Result<()> {
        let parent = if dir == root.join("src") {
            dir.join("lib.rs")
        } else {
            dir.with_extension("rs")
        };
        let source = match fs::read_to_string(parent) {
            Ok(src) => src,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => String::new(),
            Err(e) => return Err(e),
        };
        let tests = test_modules(&source);
        for entry in fs::read_dir(dir)? {
            let path = entry?.path();
            if path
                .file_stem()
                .and_then(|s| s.to_str())
                .is_some_and(|s| tests.contains(&s))
            {
                continue;
            }
            if path.is_dir() {
                collect(root, &path, files)?;
            } else if path.extension().is_some_and(|ext| ext == "rs") {
                files.push(
                    path.strip_prefix(root)
                        .unwrap()
                        .to_string_lossy()
                        .replace('\\', "/"),
                );
            }
        }
        Ok(())
    }

    for (key, directory) in [("SOLVER", "../felix-solver"), ("ADAPTER", ".")] {
        let root = Path::new(directory);
        println!("cargo:rerun-if-changed={directory}/src");
        println!("cargo:rerun-if-changed={directory}/Cargo.toml");
        let mut paths = vec!["Cargo.toml".to_owned()];
        collect(root, &root.join("src"), &mut paths)?;
        paths.sort();
        let mut hash = Sha256::new();
        for path in paths {
            hash.update(path.as_bytes());
            hash.update(&[0]);
            hash.update(&ContentHash::sha256(&fs::read(root.join(path))?).0);
        }
        println!(
            "cargo:rustc-env=FELIX_{key}_DIGEST={}",
            hash.finalize().to_hex()
        );
    }
    Ok(())
}
