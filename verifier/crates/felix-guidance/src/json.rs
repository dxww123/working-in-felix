//! Bounded reader adapted from the offline TPTP runner. Retain the exact
//! decimal tokens written by the exporter for its sorted-key SHA-256.
use felix_store::ContentHash;
use std::collections::BTreeMap;

pub(super) enum Value {
    Object(BTreeMap<String, Value>),
    Array(Vec<Value>),
    String(String),
    Boolean(bool),
    Number(String),
    Null,
}

impl Value {
    pub fn get(&self, name: &str) -> Result<&Self, String> {
        match self {
            Self::Object(fields) => fields
                .get(name)
                .ok_or_else(|| format!("missing field {name}")),
            _ => Err(format!("expected object with {name}")),
        }
    }

    pub fn get_opt(&self, name: &str) -> Option<&Self> {
        match self {
            Self::Object(fields) => fields.get(name),
            _ => None,
        }
    }

    pub fn text(&self, name: &str) -> Result<&str, String> {
        match self.get(name)? {
            Self::String(s) if !s.is_empty() => Ok(s),
            _ => Err(format!("expected string for {name}")),
        }
    }

    pub fn integer(&self, name: &str) -> Result<usize, String> {
        match self.get(name)? {
            Self::Number(s) => s
                .parse()
                .map_err(|_| format!("expected integer for {name}")),
            _ => Err(format!("expected integer for {name}")),
        }
    }

    pub fn number(&self) -> Result<f64, String> {
        match self {
            Self::Number(s) => s.parse().map_err(|_| "invalid number".into()),
            _ => Err("expected number".into()),
        }
    }

    pub fn array(&self) -> Result<&[Self], String> {
        match self {
            Self::Array(items) => Ok(items),
            _ => Err("expected array".into()),
        }
    }

    pub fn digest(&self) -> Result<String, String> {
        let mut bytes = Vec::new();
        self.canonical(&mut bytes)?;
        Ok(ContentHash::sha256(&bytes).to_hex())
    }

    // v1 weights contain arrays, numeric parameters and ASCII identifiers
    // (layer names and classifier kinds). No metadata enters this digest.
    fn canonical(&self, out: &mut Vec<u8>) -> Result<(), String> {
        fn identifier(out: &mut Vec<u8>, name: &str) -> Result<(), String> {
            if !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
                return Err("invalid weight identifier".into());
            }
            out.push(b'"');
            out.extend_from_slice(name.as_bytes());
            out.push(b'"');
            Ok(())
        }
        match self {
            Self::Object(fields) => {
                out.push(b'{');
                for (i, (key, value)) in fields.iter().enumerate() {
                    if i > 0 {
                        out.push(b',');
                    }
                    identifier(out, key)?;
                    out.push(b':');
                    value.canonical(out)?;
                }
                out.push(b'}');
            }
            Self::Array(items) => {
                out.push(b'[');
                for (i, value) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(b',');
                    }
                    value.canonical(out)?;
                }
                out.push(b']');
            }
            Self::Number(s) => out.extend_from_slice(s.as_bytes()),
            Self::String(s) => identifier(out, s)?,
            _ => return Err("unsupported weight value".into()),
        }
        Ok(())
    }
}

pub(super) fn parse(input: &str) -> Result<Value, String> {
    let mut parser = Reader(input, 2_500_000);
    let value = parser
        .value(0)
        .map_err(|e| format!("JSON byte {}: {e}", input.len() - parser.0.len()))?;
    parser.space();
    if !parser.0.is_empty() {
        return Err("trailing JSON data".into());
    }
    Ok(value)
}

struct Reader<'a>(&'a str, usize);

impl Reader<'_> {
    fn space(&mut self) {
        self.0 = self.0.trim_start_matches([' ', '\t', '\r', '\n']);
    }

    fn take(&mut self, prefix: &str) -> bool {
        if let Some(rest) = self.0.strip_prefix(prefix) {
            self.0 = rest;
            true
        } else {
            false
        }
    }

    fn value(&mut self, depth: usize) -> Result<Value, String> {
        self.1 = self.1.checked_sub(1).ok_or("value limit")?;
        if depth > 20 {
            return Err("nesting limit".into());
        }
        self.space();
        if self.take("{") {
            let mut fields = BTreeMap::new();
            self.space();
            if !self.take("}") {
                loop {
                    self.space();
                    let key = self.string()?;
                    if fields.contains_key(&key) {
                        return Err(format!("duplicate key {key:?}"));
                    }
                    self.space();
                    if !self.take(":") {
                        return Err("expected ':'".into());
                    }
                    fields.insert(key, self.value(depth + 1)?);
                    self.space();
                    if self.take("}") {
                        break;
                    }
                    if !self.take(",") {
                        return Err("expected ',' or '}'".into());
                    }
                }
            }
            Ok(Value::Object(fields))
        } else if self.take("[") {
            let mut entries = Vec::new();
            self.space();
            if !self.take("]") {
                loop {
                    entries.push(self.value(depth + 1)?);
                    self.space();
                    if self.take("]") {
                        break;
                    }
                    if !self.take(",") {
                        return Err("expected ',' or ']'".into());
                    }
                }
            }
            Ok(Value::Array(entries))
        } else if self.0.starts_with('"') {
            self.string().map(Value::String)
        } else if self.take("true") {
            Ok(Value::Boolean(true))
        } else if self.take("false") {
            Ok(Value::Boolean(false))
        } else if self.take("null") {
            Ok(Value::Null)
        } else {
            let start = self.0;
            self.take("-");
            if !self.take("0") {
                self.digits()?;
            }
            if self.take(".") {
                self.digits()?;
            }
            if self.take("e") || self.take("E") {
                if !self.take("+") {
                    self.take("-");
                }
                self.digits()?;
            }
            let raw = &start[..start.len() - self.0.len()];
            if raw.len() > 64 || !raw.parse::<f64>().is_ok_and(f64::is_finite) {
                return Err("invalid or non-finite number".into());
            }
            Ok(Value::Number(raw.into()))
        }
    }

    fn digits(&mut self) -> Result<(), String> {
        let rest = self.0.trim_start_matches(|c: char| c.is_ascii_digit());
        if rest.len() == self.0.len() {
            return Err("expected digit".into());
        }
        self.0 = rest;
        Ok(())
    }

    fn code_unit(&mut self) -> Result<u32, String> {
        let hex = self
            .0
            .get(..4)
            .filter(|s| s.as_bytes().iter().all(u8::is_ascii_hexdigit))
            .ok_or("expected four hex digits")?;
        self.0 = &self.0[4..];
        u32::from_str_radix(hex, 16).map_err(|e| e.to_string())
    }

    fn next(&mut self) -> Result<char, String> {
        let ch = self.0.chars().next().ok_or("unterminated string")?;
        self.0 = &self.0[ch.len_utf8()..];
        Ok(ch)
    }

    fn string(&mut self) -> Result<String, String> {
        if !self.take("\"") {
            return Err("expected string".into());
        }
        let mut out = String::new();
        loop {
            out.push(match self.next()? {
                '"' => return Ok(out),
                '\\' => match self.next()? {
                    c @ ('"' | '\\' | '/') => c,
                    'b' => '\x08',
                    'f' => '\x0c',
                    'n' => '\n',
                    'r' => '\r',
                    't' => '\t',
                    'u' => {
                        let mut cp = self.code_unit()?;
                        if (0xd800..=0xdbff).contains(&cp) {
                            if !self.take("\\u") {
                                return Err("missing low surrogate".into());
                            }
                            let low = self.code_unit()?;
                            if !(0xdc00..=0xdfff).contains(&low) {
                                return Err("invalid low surrogate".into());
                            }
                            cp = 0x10000 + ((cp - 0xd800) << 10) + (low - 0xdc00);
                        }
                        char::from_u32(cp).ok_or("invalid Unicode scalar")?
                    }
                    _ => return Err("invalid string escape".into()),
                },
                c if c < ' ' => return Err("unescaped control character".into()),
                c => c,
            });
        }
    }
}
