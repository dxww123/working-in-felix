//! Render untrusted fields at the CLI boundary only. Keep the original strings
//! for path resolution, structured errors and Doc-IR.
use std::fmt::{self, Display, Write};

pub(super) struct Text<T>(pub T);

struct Escaped<'a, 'b>(&'a mut fmt::Formatter<'b>);

impl Write for Escaped<'_, '_> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        let mut start = 0;
        for (i, c) in s.char_indices() {
            if c.is_control()
                || matches!(c,'\u{061c}'|'\u{200e}'|'\u{200f}'|'\u{2028}'..='\u{202e}'|'\u{2066}'..='\u{2069}')
            {
                self.0.write_str(&s[start..i])?;
                write!(self.0, "{}", c.escape_unicode())?;
                start = i + c.len_utf8();
            }
        }
        self.0.write_str(&s[start..])
    }
}

impl<T: Display> Display for Text<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(Escaped(f), "{}", self.0)
    }
}

// A diagnostic owns its final newline. Multi-line reports escape their
// individual untrusted fields before adding trusted layout.
macro_rules! diagnostic {
    ($($arg:tt)*) => {
        std::eprintln!("{}", $crate::terminal::Text(format_args!($($arg)*)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn terminal_text_preserves_math_and_escapes_controls() {
        let raw = "证明 α∈ℝ\u{9b}\u{202e}\u{2067}\r\n";
        assert_eq!(
            Text(raw).to_string(),
            r"证明 α∈ℝ\u{9b}\u{202e}\u{2067}\u{d}\u{a}"
        );
    }
}
