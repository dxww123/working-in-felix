//! Immutable, pass-local features shared by the offline observer and the
//! optional ranker. There are no proof objects or mutable arena references.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Candidate {
    pub id: u32,
    pub origin: &'static str,
    pub slot: Option<usize>,
    pub conjecture: bool,
    pub parent_count: usize,
    /// The first two parents in inference order. Long resolution chains
    /// and unit cuts are summarized rather than copied into every row.
    pub parents: Vec<u32>,
    pub age: u32,
    pub distance: u8,
    pub weight: usize,
    pub literals: usize,
    pub positive: usize,
    pub equations: usize,
    /// Preorder triples [kind, local ID, arity]. Kinds 0 and 1 are a
    /// variable and a function application. 2 and 3 are positive and
    /// negative equalities. 4 and 5 are positive and negative predicates.
    /// IDs refer to this pass, never to a pointer or a global symbol name.
    pub syntax: Vec<[u32; 3]>,
    pub syntax_truncated: bool,
}
