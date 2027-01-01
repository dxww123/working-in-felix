//! Stable frame discriminants. All ordinary fields are little-endian u32
//! (including table indices and list lengths). Exceptions are global bytes and
//! fixed-width signed i128 literals. The end tag must be the last byte.
//! Context and evidence tables reserve slot zero for the empty value.

pub(super) const MAGIC: &[u8; 8] = b"FLXPRF01";
pub(super) const INPUT_MAGIC: &[u8; 8] = b"FLXINP01";
pub(super) const INPUT: u8 = 9;

pub(super) const END: u8 = 0;
pub(super) const GLOBAL: u8 = 1;
pub(super) const PROP: u8 = 2;
pub(super) const SET: u8 = 3;
pub(super) const ARROW: u8 = 4;
pub(super) const CONTEXT: u8 = 5;
pub(super) const SCOPE: u8 = 6;
pub(super) const ROOT: u8 = 7;
pub(super) const EVIDENCE: u8 = 8;

pub(super) const BOUND: u8 = 16;
pub(super) const TERM_GLOBAL: u8 = 17;
pub(super) const INTRINSIC: u8 = 18;
pub(super) const LOGICAL_SELECT: u8 = 19;
pub(super) const OPAQUE_INTEGER: u8 = 20;
pub(super) const APP: u8 = 21;
pub(super) const LAM: u8 = 22;
pub(super) const FALSUM: u8 = 23;
pub(super) const TRUTH: u8 = 24;
pub(super) const NOT: u8 = 25;
pub(super) const AND: u8 = 26;
pub(super) const OR: u8 = 27;
pub(super) const IMP: u8 = 28;
pub(super) const EQ: u8 = 29;
pub(super) const FORALL: u8 = 30;
pub(super) const EXISTS: u8 = 31;

pub(super) const USE_IMPORTED_FACT: u8 = 32;
pub(super) const USE_LOCAL_HYPOTHESIS: u8 = 33;
pub(super) const USE_FOUNDATION_FACT: u8 = 34;
pub(super) const TRUTH_INTRODUCTION: u8 = 35;
pub(super) const NEGATION_INTRODUCTION: u8 = 36;
pub(super) const NEGATION_ELIMINATION: u8 = 37;
pub(super) const CONJUNCTION_INTRODUCTION: u8 = 38;
pub(super) const CONJUNCTION_LEFT_ELIMINATION: u8 = 39;
pub(super) const CONJUNCTION_RIGHT_ELIMINATION: u8 = 40;
pub(super) const DISJUNCTION_LEFT_INTRODUCTION: u8 = 41;
pub(super) const DISJUNCTION_RIGHT_INTRODUCTION: u8 = 42;
pub(super) const DISJUNCTION_ELIMINATION: u8 = 43;
pub(super) const EXISTENTIAL_INTRODUCTION: u8 = 44;
pub(super) const EXISTENTIAL_ELIMINATION: u8 = 45;
pub(super) const IMPLICATION_ELIMINATION: u8 = 46;
pub(super) const FORALL_ELIMINATION: u8 = 47;
pub(super) const FALSUM_ELIMINATION: u8 = 48;
pub(super) const IMPLICATION_INTRODUCTION: u8 = 49;
pub(super) const FORALL_INTRODUCTION: u8 = 50;
pub(super) const CONVERT_JUDGEMENT: u8 = 51;
pub(super) const EQUALITY_REFLEXIVITY: u8 = 52;
pub(super) const EQUALITY_CONGRUENCE_APPLICATION: u8 = 53;
pub(super) const EQUALITY_CONGRUENCE_LAMBDA: u8 = 54;
pub(super) const EQUALITY_MODUS_PONENS: u8 = 55;
pub(super) const APPLY_SET_LFP_BOUND: u8 = 56;
pub(super) const APPLY_SET_LFP_LEAST: u8 = 57;
pub(super) const APPLY_SET_LFP_FIXED: u8 = 58;
pub(super) const APPLY_SET_LFP_INDUCT: u8 = 59;
