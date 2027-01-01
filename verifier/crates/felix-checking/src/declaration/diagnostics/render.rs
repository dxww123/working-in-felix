//! Iterative, strictly bounded pretty printing of the elaborated core.
//! Names come only from the active binder scope and the actual object's ID.
use super::*;

const TERM_NODES: usize = 160;
const TERM_BYTES: usize = 768;
const TERM_BYTES_FULL: usize = 2048;
const TERM_NODES_FULL: usize = 400;
const TERM_ARGS: usize = 24;
const SINGLETON_EQ_BUDGET: usize = 96;
const ELLIPSIS: &str = "…";

fn terms_equal_bounded(
    left: &CanonicalTerm<GlobalId>,
    right: &CanonicalTerm<GlobalId>,
    mut budget: usize,
) -> bool {
    use CanonicalTerm::*;
    let mut stack = vec![(left, right)];
    while let Some((a, b)) = stack.pop() {
        if std::ptr::eq(a, b) {
            continue;
        }
        if budget == 0 {
            return false;
        }
        budget -= 1;
        match (a, b) {
            (Bound(i), Bound(j)) => {
                if i != j {
                    return false;
                }
            }
            (Global(i), Global(j)) => {
                if i != j {
                    return false;
                }
            }
            (Intrinsic(i), Intrinsic(j)) => {
                if i != j {
                    return false;
                }
            }
            (OpaqueInteger(i), OpaqueInteger(j)) => {
                if i != j {
                    return false;
                }
            }
            (LogicalSelect(t1), LogicalSelect(t2)) => {
                if t1 != t2 {
                    return false;
                }
            }
            (Falsum, Falsum) | (Truth, Truth) => {}
            (Not(x), Not(y)) => stack.push((x, y)),
            (And(a1, a2), And(b1, b2))
            | (Or(a1, a2), Or(b1, b2))
            | (Imp(a1, a2), Imp(b1, b2))
            | (App(a1, a2), App(b1, b2)) => {
                stack.push((a2, b2));
                stack.push((a1, b1));
            }
            (Eq(t1, a1, a2), Eq(t2, b1, b2)) => {
                if t1 != t2 {
                    return false;
                }
                stack.push((a2, b2));
                stack.push((a1, b1));
            }
            (Forall(t1, x), Forall(t2, y))
            | (Exists(t1, x), Exists(t2, y))
            | (Lam(t1, x), Lam(t2, y)) => {
                if t1 != t2 {
                    return false;
                }
                stack.push((x, y));
            }
            _ => return false,
        }
    }
    true
}

type RecordEntries<'a> = Vec<(String, &'a CanonicalTerm<GlobalId>)>;
type RecordUnion<'a> = (RecordEntries<'a>, Option<&'a CanonicalTerm<GlobalId>>);

fn match_binary_intrinsic(
    term: &CanonicalTerm<GlobalId>,
    tag: CoreIntrinsicTag,
) -> Option<(&CanonicalTerm<GlobalId>, &CanonicalTerm<GlobalId>)> {
    let CanonicalTerm::App(f, b) = term else {
        return None;
    };
    let CanonicalTerm::App(head, a) = f.as_ref() else {
        return None;
    };
    (matches!(head.as_ref(), CanonicalTerm::Intrinsic(t) if *t == tag)).then_some((a, b))
}

fn match_unary_intrinsic(
    term: &CanonicalTerm<GlobalId>,
    tag: CoreIntrinsicTag,
) -> Option<&CanonicalTerm<GlobalId>> {
    let CanonicalTerm::App(head, arg) = term else {
        return None;
    };
    (matches!(head.as_ref(), CanonicalTerm::Intrinsic(t) if *t == tag)).then_some(arg)
}

fn match_record_entry<'a>(
    term: &'a CanonicalTerm<GlobalId>,
    structures: &StructureRegistry,
) -> Option<(String, &'a CanonicalTerm<GlobalId>)> {
    let (p1, p2) = match_binary_intrinsic(term, CoreIntrinsicTag::PairSet)?;
    if !terms_equal_bounded(p1, p2, SINGLETON_EQ_BUDGET) {
        return None;
    }
    let (sel, val) = match_binary_intrinsic(p1, CoreIntrinsicTag::OrderedPair)?;
    let CanonicalTerm::Global(sel_id) = sel else {
        return None;
    };
    let (is_selector, label) = structures.display_field_global(*sel_id)?;
    is_selector.then_some((label, val))
}

fn peel_record_union<'a>(
    term: &'a CanonicalTerm<GlobalId>,
    structures: &StructureRegistry,
) -> Option<RecordUnion<'a>> {
    let mut entries = Vec::new();
    let mut cur = term;
    while entries.len() < TERM_ARGS {
        let Some(inner) = match_unary_intrinsic(cur, CoreIntrinsicTag::FamilyUnion) else {
            break;
        };
        let Some((lhs, rhs)) = match_binary_intrinsic(inner, CoreIntrinsicTag::PairSet) else {
            break;
        };
        if terms_equal_bounded(lhs, rhs, SINGLETON_EQ_BUDGET) {
            break;
        }
        if let Some(entry) = match_record_entry(lhs, structures) {
            entries.push(entry);
            cur = rhs;
        } else if let Some(entry) = match_record_entry(rhs, structures) {
            entries.push(entry);
            cur = lhs;
        } else {
            break;
        }
    }
    if entries.is_empty() {
        return None;
    }
    if entries.len() < TERM_ARGS {
        if let Some(last_entry) = match_record_entry(cur, structures) {
            entries.push(last_entry);
            return Some((entries, None));
        }
    }
    let tail = (!matches!(cur, CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty))).then_some(cur);
    Some((entries, tail))
}

pub(super) fn render_type(ty: &CoreType) -> std::borrow::Cow<'static, str> {
    use std::borrow::Cow;
    match ty {
        CoreType::Prop => return Cow::Borrowed("Prop"),
        CoreType::Set => return Cow::Borrowed("Set"),
        CoreType::Arrow(_, _) => {}
    }
    enum Item<'a> {
        Ty(&'a CoreType),
        Text(&'static str),
    }
    let mut output = String::new();
    let mut stack = vec![Item::Ty(ty)];
    while let Some(item) = stack.pop() {
        if output.len() > 128 {
            output.push('…');
            break;
        }
        match item {
            Item::Ty(CoreType::Arrow(from, to)) => {
                output.push('(');
                stack.extend([
                    Item::Text(")"),
                    Item::Ty(to),
                    Item::Text(" → "),
                    Item::Ty(from),
                ]);
            }
            Item::Ty(CoreType::Set) => output.push_str("Set"),
            Item::Ty(CoreType::Prop) => output.push_str("Prop"),
            Item::Text(s) => output.push_str(s),
        }
    }
    Cow::Owned(output)
}

pub(super) struct Renderer<'a> {
    closure: &'a ObjectClosure,
    structures: &'a StructureRegistry,
    frame: Option<&'a Frame>,
    depth: usize,
    max_nodes: usize,
    max_bytes: usize,
    pub(super) truncated: bool,
}

enum Piece<'a> {
    Term(&'a CanonicalTerm<GlobalId>, usize),
    Text(&'static str),
    Owned(String),
}

impl<'a> Renderer<'a> {
    pub(super) fn new(driver: &'a ModuleDriver, depth: usize) -> Self {
        let (max_nodes, max_bytes) = if driver.proof_trace.full_detail {
            (TERM_NODES_FULL, TERM_BYTES_FULL)
        } else {
            (TERM_NODES, TERM_BYTES)
        };
        Self {
            closure: &driver.closure,
            structures: &driver.structures,
            frame: driver.proof_trace.frames.last(),
            depth,
            max_nodes,
            max_bytes,
            truncated: false,
        }
    }

    pub(super) fn local(&mut self, ix: usize) -> std::borrow::Cow<'a, str> {
        // A decomposition may introduce binders inside the actual ATP task.
        // Account for them without attributing their names to outer variables.
        let name = self.frame.and_then(|f| {
            let extra = self.depth.checked_sub(f.depth)?;
            let i = ix.checked_sub(extra)?;
            let name = f.names.get(i)?;
            // Induction can shadow a binder while the outer one still occurs
            // in the kernel context. Never print both as the same variable.
            (!f.names[..i].contains(name)).then_some(name)
        });
        match name {
            Some(n) if !n.is_empty() => std::borrow::Cow::Borrowed(n.as_str()),
            _ => {
                self.truncated = true;
                std::borrow::Cow::Owned(format!("<local#{ix}>"))
            }
        }
    }

    fn finish_truncated(&mut self, out: &mut String) {
        self.truncated = true;
        if self.max_bytes < ELLIPSIS.len() {
            out.truncate(out.floor_char_boundary(self.max_bytes));
            return;
        }
        if out.len().saturating_add(ELLIPSIS.len()) > self.max_bytes {
            let keep = out.floor_char_boundary(self.max_bytes - ELLIPSIS.len());
            out.truncate(keep);
        }
        if !out.ends_with(ELLIPSIS) {
            out.push_str(ELLIPSIS);
        }
    }

    fn push_bounded(&mut self, out: &mut String, s: &str) -> bool {
        let remaining = self.max_bytes.saturating_sub(out.len());
        if s.len() <= remaining {
            out.push_str(s);
            return true;
        }
        let prefix_budget = self
            .max_bytes
            .saturating_sub(ELLIPSIS.len())
            .saturating_sub(out.len());
        let take = s.floor_char_boundary(prefix_budget);
        out.push_str(&s[..take]);
        self.finish_truncated(out);
        false
    }

    fn record_field_prefix(&mut self, label: &str) -> Piece<'static> {
        if label.len() <= NAME_BYTES && !label.starts_with('\0') {
            Piece::Owned(format!("#{label} := "))
        } else {
            self.truncated = true;
            Piece::Text("#<global> := ")
        }
    }

    pub(super) fn term(&mut self, root: &CanonicalTerm<GlobalId>) -> (String, u64) {
        use CanonicalTerm::*;
        use Piece::*;
        let mut used = 0;
        let mut out = String::new();
        let mut work = vec![Term(root, 0)];
        let mut nodes_left = self.max_nodes;
        while let Some(piece) = work.pop() {
            if nodes_left == 0 || out.len() >= self.max_bytes {
                self.finish_truncated(&mut out);
                break;
            }
            let (term, depth) = match piece {
                Text(s) => {
                    if !self.push_bounded(&mut out, s) {
                        break;
                    }
                    continue;
                }
                Owned(s) => {
                    if !self.push_bounded(&mut out, &s) {
                        break;
                    }
                    continue;
                }
                Term(t, d) => (t, d),
            };
            nodes_left -= 1;
            match term {
                Bound(ix) if *ix < depth => {
                    let s = format!("@{}", depth - 1 - ix);
                    if !self.push_bounded(&mut out, &s) {
                        break;
                    }
                }
                Bound(ix) => {
                    let i = ix - depth;
                    if i < NAMES {
                        used |= 1u64 << i;
                    }
                    let local = self.local(i);
                    if !self.push_bounded(&mut out, &local) {
                        break;
                    }
                }
                Global(id) => match self.closure.lookup_id(*id) {
                    // Built-in carrier projection keeps its canonical short name.
                    Some(obj)
                        if obj.owner == BUILTIN_MODULE_ID
                            && obj.name == "__proj_builtin_onesorted_structure_carrier" =>
                    {
                        if !self.push_bounded(&mut out, "carrier") {
                            break;
                        }
                    }
                    Some(obj) => {
                        if let Some((is_selector, label)) =
                            self.structures.display_field_global(*id)
                        {
                            if label.len() <= NAME_BYTES && !label.starts_with('\0') {
                                let ok = (!is_selector || self.push_bounded(&mut out, "#"))
                                    && self.push_bounded(&mut out, &label);
                                if !ok {
                                    break;
                                }
                            } else {
                                self.truncated = true;
                                if !self.push_bounded(&mut out, "<global>") {
                                    break;
                                }
                            }
                        } else if obj.name.len() <= NAME_BYTES && !obj.name.starts_with('\0') {
                            if !self.push_bounded(&mut out, &obj.name) {
                                break;
                            }
                        } else {
                            self.truncated = true;
                            if !self.push_bounded(&mut out, "<global>") {
                                break;
                            }
                        }
                    }
                    _ => {
                        self.truncated = true;
                        if !self.push_bounded(&mut out, "<global>") {
                            break;
                        }
                    }
                },
                Intrinsic(CoreIntrinsicTag::Empty) => {
                    if !self.push_bounded(&mut out, "∅") {
                        break;
                    }
                }
                Intrinsic(CoreIntrinsicTag::FamilyUnion) => {
                    if !self.push_bounded(&mut out, "⋃") {
                        break;
                    }
                }
                Intrinsic(CoreIntrinsicTag::PowerSet) => {
                    if !self.push_bounded(&mut out, "𝒫") {
                        break;
                    }
                }
                Intrinsic(CoreIntrinsicTag::FirstProjection) => {
                    if !self.push_bounded(&mut out, "fst") {
                        break;
                    }
                }
                Intrinsic(CoreIntrinsicTag::SecondProjection) => {
                    if !self.push_bounded(&mut out, "snd") {
                        break;
                    }
                }
                Intrinsic(tag) => {
                    let s = format!("{tag:?}");
                    if !self.push_bounded(&mut out, &s) {
                        break;
                    }
                }
                LogicalSelect(ty) => {
                    let s = format!("select[{}]", render_type(ty));
                    if !self.push_bounded(&mut out, &s) {
                        break;
                    }
                }
                OpaqueInteger(n) => {
                    let s = format!("{}", n.0);
                    if !self.push_bounded(&mut out, &s) {
                        break;
                    }
                }
                Falsum => {
                    if !self.push_bounded(&mut out, "⊥") {
                        break;
                    }
                }
                Truth => {
                    if !self.push_bounded(&mut out, "⊤") {
                        break;
                    }
                }
                Not(t) => {
                    if !self.push_bounded(&mut out, "¬(") {
                        break;
                    }
                    work.extend([Text(")"), Term(t, depth)]);
                }
                And(l, r) | Or(l, r) | Imp(l, r) | Eq(_, l, r) => {
                    let op = match term {
                        And(_, _) => " ∧ ",
                        Or(_, _) => " ∨ ",
                        Imp(_, _) => " → ",
                        Eq(CoreType::Prop, _, _) => " ↔ ",
                        _ => " = ",
                    };
                    let parenthesize = !std::ptr::eq(term, root);
                    if parenthesize {
                        if !self.push_bounded(&mut out, "(") {
                            break;
                        }
                        work.push(Text(")"));
                    }
                    work.extend([Term(r, depth), Text(op), Term(l, depth)]);
                }
                Forall(ty, b) | Exists(ty, b) | Lam(ty, b) => {
                    let op = match term {
                        Forall(..) => "∀",
                        Exists(..) => "∃",
                        _ => "λ",
                    };
                    let s = format!("({op}@{depth}:{}. ", render_type(ty));
                    if !self.push_bounded(&mut out, &s) {
                        break;
                    }
                    work.extend([Text(")"), Term(b, depth + 1)]);
                }
                App(..) => {
                    if let Some((a, b)) = match_binary_intrinsic(term, CoreIntrinsicTag::Member) {
                        work.extend([Term(b, depth), Text(" ∈ "), Term(a, depth)]);
                        continue;
                    }
                    if let Some((a, b)) =
                        match_binary_intrinsic(term, CoreIntrinsicTag::OrderedPair)
                    {
                        if !self.push_bounded(&mut out, "⟨") {
                            break;
                        }
                        work.extend([Text("⟩"), Term(b, depth), Text(", "), Term(a, depth)]);
                        continue;
                    }
                    if let Some((a, b)) = match_binary_intrinsic(term, CoreIntrinsicTag::PairSet) {
                        if let Some((label, val)) = match_record_entry(term, self.structures) {
                            if !self.push_bounded(&mut out, "{") {
                                break;
                            }
                            let prefix = self.record_field_prefix(&label);
                            work.extend([Text("}"), Term(val, depth), prefix]);
                        } else if terms_equal_bounded(a, b, SINGLETON_EQ_BUDGET) {
                            if !self.push_bounded(&mut out, "{") {
                                break;
                            }
                            work.extend([Text("}"), Term(a, depth)]);
                        } else {
                            if !self.push_bounded(&mut out, "{") {
                                break;
                            }
                            work.extend([Text("}"), Term(b, depth), Text(", "), Term(a, depth)]);
                        }
                        continue;
                    }
                    if let Some((entries, tail)) = peel_record_union(term, self.structures) {
                        if let Some(rest) = tail {
                            if !std::ptr::eq(term, root) {
                                if !self.push_bounded(&mut out, "(") {
                                    break;
                                }
                                work.push(Text(")"));
                            }
                            work.extend([Term(rest, depth), Text(" ∪ ")]);
                        }
                        if !self.push_bounded(&mut out, "{") {
                            break;
                        }
                        work.push(Text("}"));
                        for (i, (label, val)) in entries.into_iter().enumerate().rev() {
                            let prefix = self.record_field_prefix(&label);
                            work.push(Term(val, depth));
                            work.push(prefix);
                            if i != 0 {
                                work.push(Text(", "));
                            }
                        }
                        continue;
                    }
                    if let Some(inner) = match_unary_intrinsic(term, CoreIntrinsicTag::FamilyUnion)
                    {
                        if let Some((a, b)) =
                            match_binary_intrinsic(inner, CoreIntrinsicTag::PairSet)
                        {
                            if !terms_equal_bounded(a, b, SINGLETON_EQ_BUDGET) {
                                let parenthesize = !std::ptr::eq(term, root);
                                if parenthesize {
                                    if !self.push_bounded(&mut out, "(") {
                                        break;
                                    }
                                    work.push(Text(")"));
                                }
                                work.extend([Term(b, depth), Text(" ∪ "), Term(a, depth)]);
                                continue;
                            }
                        }
                    }
                    // Do not build a full application spine for a pathological term.
                    let mut head = term;
                    work.push(Text(")"));
                    let mut count = 0;
                    while let App(fun, arg) = head {
                        if count == TERM_ARGS {
                            self.truncated = true;
                            break;
                        }
                        if count != 0 {
                            work.push(Text(", "));
                        }
                        work.push(Term(arg, depth));
                        head = fun;
                        count += 1;
                    }
                    work.push(Text("("));
                    if matches!(head, App(..)) {
                        work.push(Text("…"));
                    } else {
                        work.push(Term(head, depth));
                    }
                }
            }
        }
        debug_assert!(out.len() <= self.max_bytes);
        (out, used)
    }
}
