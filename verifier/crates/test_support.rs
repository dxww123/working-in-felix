use std::path::{Path, PathBuf};

// The current library and the historical regression fixtures have different
// preludes. Each crate includes this file from verifier/crates/<crate>.
#[allow(dead_code)]
pub fn library_checkout() -> PathBuf {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(3)
        .expect("expected verifier/crates/<crate>");
    assert!(
        root.join("library/prelude.tex").is_file() && root.join("library/everything.tex").is_file(),
        "missing bundled Felix library in {}",
        root.display()
    );
    root.to_path_buf()
}

#[allow(dead_code)]
pub fn library_root() -> PathBuf {
    library_checkout().join("library")
}

#[allow(dead_code)]
pub fn sources_root() -> PathBuf {
    let root = std::env::var_os("FELIX_TEST_SOURCES")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .parent()
                .unwrap()
                .join("felix-checking/tests/fixtures")
        });
    assert!(
        root.join("library/prelude.tex").is_file()
            && root.join("test/phase5/recursion-headers.tex").is_file(),
        "incomplete Felix regression fixtures in {}",
        root.display()
    );
    root
}
