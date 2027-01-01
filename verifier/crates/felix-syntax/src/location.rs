//! Source locations and located wrappers (`Felix.Report.Location`).

use std::fmt;
use std::sync::Arc;

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct SourceDescriptor {
    pub label: Arc<str>,
}

impl SourceDescriptor {
    pub fn new(label: impl Into<Arc<str>>) -> Self {
        Self {
            label: label.into(),
        }
    }

    pub fn anonymous() -> Self {
        Self::new("<anonymous>")
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct Location {
    pub source: SourceDescriptor,
    pub line: usize,
    pub column: usize,
}

impl Location {
    pub fn new(source: SourceDescriptor, line: usize, column: usize) -> Self {
        Self {
            source,
            line,
            column,
        }
    }

    pub fn anonymous(line: usize, column: usize) -> Self {
        Self::new(SourceDescriptor::anonymous(), line, column)
    }
}

impl fmt::Display for Location {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}:{}", self.source.label, self.line, self.column)
    }
}

#[derive(Clone, Debug)]
pub struct Located<T> {
    pub location: Location,
    pub value: T,
    /// Original character width for scanned tokens whose canonical value loses
    /// surface length (e.g. leading-zero integers like `01`, `R15-G2-P3-4`).
    /// `0` means unspecified (falls back to expected width). Ignored by
    /// equality, ordering, and hashing.
    pub(crate) raw_width: usize,
}

impl<T: PartialEq> PartialEq for Located<T> {
    fn eq(&self, other: &Self) -> bool {
        self.location == other.location && self.value == other.value
    }
}

impl<T: Eq> Eq for Located<T> {}

impl<T: PartialOrd> PartialOrd for Located<T> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        match self.location.partial_cmp(&other.location) {
            Some(std::cmp::Ordering::Equal) => self.value.partial_cmp(&other.value),
            ord => ord,
        }
    }
}

impl<T: Ord> Ord for Located<T> {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.location
            .cmp(&other.location)
            .then_with(|| self.value.cmp(&other.value))
    }
}

impl<T: std::hash::Hash> std::hash::Hash for Located<T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.location.hash(state);
        self.value.hash(state);
    }
}

impl<T> Located<T> {
    pub fn new(location: Location, value: T) -> Self {
        Self {
            location,
            value,
            raw_width: 0,
        }
    }

    pub(crate) fn with_raw_width(location: Location, value: T, raw_width: usize) -> Self {
        Self {
            location,
            value,
            raw_width,
        }
    }

    pub fn map<U>(self, f: impl FnOnce(T) -> U) -> Located<U> {
        Located {
            location: self.location,
            value: f(self.value),
            raw_width: self.raw_width,
        }
    }
}
