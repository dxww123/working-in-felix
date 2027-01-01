//! Dependency-free, single-line output for the opt-in collector. Only
//! integers, booleans, strings, nulls, arrays and named fields occur here.
use super::{Candidate, Parameter, Probe, Row, Sampling, Specification, Strategy, Trace};
use std::io::{self, Write};

impl Trace {
    /// Write one complete JSON object, with no trailing line separator.
    pub fn write_json(&self, out: &mut impl Write) -> io::Result<()> {
        self.encode(out)
    }
}

trait Encode {
    fn encode(&self, out: &mut impl Write) -> io::Result<()>;
}

macro_rules! fields {
    ($name:ty,$first:ident $(,$field:ident)* $(,)?) => {
        impl Encode for $name{
            fn encode(&self,out:&mut impl Write)->io::Result<()>{
                out.write_all(concat!("{\"",stringify!($first),"\":").as_bytes())?;
                self.$first.encode(out)?;
                $(
                    out.write_all(concat!(",\"",stringify!($field),"\":").as_bytes())?;
                    self.$field.encode(out)?;
                )*
                out.write_all(b"}")
            }
        }
    };
}

fields!(Trace, sampling, selections, sampled, truncated, strategies, probes, rows);
fields!(
    Probe,
    index,
    after_strategies,
    engine,
    tier,
    input_count,
    remaining_before,
    remaining_after,
    cap,
    reported,
    generated,
    result
);
fields!(Sampling, every, limit, alternatives);
fields!(
    Strategy,
    index,
    engine,
    tier,
    input_count,
    cap,
    clause_limit,
    specification,
    work,
    generated,
    selections,
    result,
    used_clauses
);
fields!(
    Row,
    strategy,
    step,
    queue,
    active,
    passive,
    work_before,
    work,
    generated,
    given,
    alternatives,
    activated,
    result
);
fields!(
    Candidate,
    id,
    origin,
    slot,
    conjecture,
    parent_count,
    parents,
    age,
    distance,
    weight,
    literals,
    positive,
    equations,
    syntax,
    syntax_truncated
);

impl Encode for [u32; 3] {
    fn encode(&self, out: &mut impl Write) -> io::Result<()> {
        self.as_slice().encode(out)
    }
}

macro_rules! scalar {
    ($($t:ty),*)=>{$(
        impl Encode for $t {
            fn encode(&self,out:&mut impl Write)->io::Result<()>{write!(out,"{self}")}
        }
    )*};
}

scalar!(usize, u8, u32, bool);

impl Encode for str {
    fn encode(&self, out: &mut impl Write) -> io::Result<()> {
        out.write_all(b"\"")?;
        let mut start = 0;
        for (idx, b) in self.bytes().enumerate() {
            if b < 32 || b == b'\\' || b == b'"' {
                out.write_all(&self.as_bytes()[start..idx])?;
                write!(out, "\\u{b:04x}")?;
                start = idx + 1;
            }
        }
        out.write_all(&self.as_bytes()[start..])?;
        out.write_all(b"\"")
    }
}

impl<T: Encode> Encode for [T] {
    fn encode(&self, out: &mut impl Write) -> io::Result<()> {
        out.write_all(b"[")?;
        for (i, v) in self.iter().enumerate() {
            if i != 0 {
                out.write_all(b",")?;
            }
            v.encode(out)?;
        }
        out.write_all(b"]")
    }
}

impl<T: Encode> Encode for Option<T> {
    fn encode(&self, out: &mut impl Write) -> io::Result<()> {
        match self {
            Some(v) => v.encode(out),
            None => out.write_all(b"null"),
        }
    }
}

impl Encode for Specification {
    fn encode(&self, out: &mut impl Write) -> io::Result<()> {
        out.write_all(b"{")?;
        for (i, (key, v)) in self.0.iter().enumerate() {
            if i != 0 {
                out.write_all(b",")?;
            }
            key.encode(out)?;
            out.write_all(b":")?;
            match v {
                Parameter::Name(name) => name.encode(out)?,
                Parameter::Count(n) => n.encode(out)?,
                Parameter::Flag(b) => b.encode(out)?,
            }
        }
        out.write_all(b"}")
    }
}
