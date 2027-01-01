use super::*;

pub(crate) fn quoted(text: &str) -> String {
    let mut writer = JsonWriter::new(Vec::new());
    writer.str(text).expect("in-memory JSON encoding");
    String::from_utf8(writer.inner).expect("writer preserves UTF-8")
}

pub(super) struct JsonWriter<W: Write> {
    inner: W,
}

impl<W: Write> JsonWriter<W> {
    pub(super) fn new(inner: W) -> Self {
        Self { inner }
    }

    pub(super) fn raw(&mut self, s: &str) -> io::Result<()> {
        self.inner.write_all(s.as_bytes())
    }

    pub(super) fn usize(&mut self, v: usize) -> io::Result<()> {
        write!(self.inner, "{v}")
    }

    pub(super) fn u8(&mut self, v: u8) -> io::Result<()> {
        write!(self.inner, "{v}")
    }

    pub(super) fn str(&mut self, s: &str) -> io::Result<()> {
        self.inner.write_all(b"\"")?;
        let mut last = 0usize;
        for (i, ch) in s.char_indices() {
            let esc: Option<&str> = match ch {
                '"' => Some("\\\""),
                '\\' => Some("\\\\"),
                '\n' => Some("\\n"),
                '\r' => Some("\\r"),
                '\t' => Some("\\t"),
                '\x08' => Some("\\b"),
                '\x0c' => Some("\\f"),
                c if (c as u32) < 0x20 => None,
                _ => continue,
            };
            if i > last {
                self.inner.write_all(&s.as_bytes()[last..i])?;
            }
            if let Some(e) = esc {
                self.inner.write_all(e.as_bytes())?;
            } else {
                write!(self.inner, "\\u{:04x}", ch as u32)?;
            }
            last = i + ch.len_utf8();
        }
        if last < s.len() {
            self.inner.write_all(&s.as_bytes()[last..])?;
        }
        self.inner.write_all(b"\"")
    }

    pub(super) fn kv_str(&mut self, key: &str, val: &str, first: bool) -> io::Result<()> {
        if !first {
            self.raw(",")?;
        }
        self.str(key)?;
        self.raw(":")?;
        self.str(val)
    }

    pub(super) fn kv_bool(&mut self, key: &str, val: bool, first: bool) -> io::Result<()> {
        if !first {
            self.raw(",")?;
        }
        self.str(key)?;
        self.raw(if val { ":true" } else { ":false" })
    }

    pub(super) fn kv_usize(&mut self, key: &str, val: usize, first: bool) -> io::Result<()> {
        if !first {
            self.raw(",")?;
        }
        self.str(key)?;
        self.raw(":")?;
        self.usize(val)
    }

    // The flag is graph-wide, even in a module that has no direct escapes.
    pub(super) fn authority(&mut self, checked: Option<AuthoritySummary>) -> io::Result<()> {
        self.kv_bool(
            "verified",
            checked.is_some_and(AuthoritySummary::is_clean),
            false,
        )?;
        if let Some(counts) = checked.filter(|c| !c.is_clean()) {
            self.raw(",\"graph_authority\":{")?;
            self.kv_usize("source_axioms", counts.source_axioms, true)?;
            self.kv_usize("omitted_proofs", counts.omitted, false)?;
            self.raw("}")?;
        }
        Ok(())
    }

    pub(super) fn flush(&mut self) -> io::Result<()> {
        self.inner.flush()
    }
}

pub(super) fn write_nodes<W: Write>(w: &mut JsonWriter<W>, nodes: &[DocNode]) -> io::Result<()> {
    w.raw("[")?;
    for (idx, n) in nodes.iter().enumerate() {
        if idx > 0 {
            w.raw(",")?;
        }
        write_node(w, n)?;
    }
    w.raw("]")
}

fn write_node<W: Write>(w: &mut JsonWriter<W>, node: &DocNode) -> io::Result<()> {
    match node {
        DocNode::Txt(v) => {
            w.raw("{\"t\":\"txt\",\"v\":")?;
            w.str(v)?;
            w.raw("}")
        }
        DocNode::Kw { text, target } => {
            w.raw("{\"t\":\"kw\",\"v\":")?;
            w.str(text)?;
            if let Some(t) = target {
                w.raw(",\"ref\":")?;
                w.str(t)?;
            }
            w.raw("}")
        }
        DocNode::Var {
            base,
            sub,
            primes,
            vid,
        } => {
            w.raw("{\"t\":\"var\",\"v\":")?;
            w.str(base)?;
            if let Some(s) = sub {
                w.raw(",\"sub\":")?;
                w.str(s)?;
            }
            if *primes > 0 {
                w.raw(",\"p\":")?;
                w.usize(*primes)?;
            }
            if let Some(id) = vid {
                w.raw(",\"vid\":")?;
                w.str(id)?;
            }
            w.raw("}")
        }
        DocNode::Num(v) => {
            w.raw("{\"t\":\"num\",\"v\":")?;
            w.str(v)?;
            w.raw("}")
        }
        DocNode::Sym { text, target } => {
            w.raw("{\"t\":\"sym\",\"v\":")?;
            w.str(text)?;
            if let Some(t) = target {
                w.raw(",\"ref\":")?;
                w.str(t)?;
            }
            w.raw("}")
        }
        DocNode::Type(v) => {
            w.raw("{\"t\":\"type\",\"v\":")?;
            w.str(v)?;
            w.raw("}")
        }
        DocNode::Math(c) => {
            w.raw("{\"t\":\"math\",\"c\":")?;
            write_nodes(w, c)?;
            w.raw("}")
        }
        DocNode::DeclarationList(children) => {
            w.raw("{\"t\":\"grp\",\"list\":\"enumerate\",\"list_kind\":\"declaration\",\"c\":")?;
            write_nodes(w, children)?;
            w.raw("}")
        }
        DocNode::ConjunctionList { ordered, children } => {
            w.raw("{\"t\":\"grp\",\"list\":")?;
            w.str(if *ordered { "enumerate" } else { "itemize" })?;
            w.raw(",\"c\":")?;
            write_nodes(w, children)?;
            w.raw("}")
        }
        DocNode::Grp(c) => {
            w.raw("{\"t\":\"grp\",\"c\":")?;
            write_nodes(w, c)?;
            w.raw("}")
        }
        DocNode::Fence {
            left,
            right,
            target,
            children,
        } => {
            w.raw("{\"t\":\"fence\",\"l\":")?;
            w.str(left)?;
            w.raw(",\"r\":")?;
            w.str(right)?;
            if let Some(t) = target {
                w.raw(",\"ref\":")?;
                w.str(t)?;
            }
            w.raw(",\"c\":")?;
            write_nodes(w, children)?;
            w.raw("}")
        }
        DocNode::SetComp { target, lhs, rhs } => {
            w.raw("{\"t\":\"setcomp\",\"ref\":")?;
            w.str(target)?;
            w.raw(",\"lhs\":")?;
            write_nodes(w, lhs)?;
            w.raw(",\"rhs\":")?;
            write_nodes(w, rhs)?;
            w.raw("}")
        }
        DocNode::MathHint {
            kind,
            marker,
            fallback,
            target,
            neg,
            self_head,
            args,
        } => {
            w.raw("{\"t\":\"math_hint\"")?;
            w.kv_str("cat", kind.name(), false)?;
            w.kv_str("m", marker, false)?;
            w.kv_str("fallback", fallback, false)?;
            if let Some(t) = target {
                w.kv_str("ref", t, false)?;
            }
            if *neg {
                w.raw(",\"neg\":true")?;
            }
            if *self_head {
                w.raw(",\"head\":true")?;
            }
            w.raw(",\"a\":[")?;
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    w.raw(",")?;
                }
                write_nodes(w, a)?;
            }
            w.raw("]}")
        }
        DocNode::Phrase {
            kind,
            marker,
            target,
            neg,
            self_head,
            plural,
            children,
        } => {
            w.raw("{\"t\":\"phrase\"")?;
            w.kv_str("cat", kind.name(), false)?;
            w.kv_str("m", marker, false)?;
            if let Some(t) = target {
                w.kv_str("ref", t, false)?;
            }
            if *neg {
                w.raw(",\"neg\":true")?;
            }
            if *self_head {
                w.raw(",\"head\":true")?;
            }
            if *plural {
                w.raw(",\"plural\":true")?;
            }
            w.raw(",\"c\":")?;
            write_nodes(w, children)?;
            w.raw("}")
        }
        DocNode::Ref {
            target,
            kind,
            label,
            self_head,
            children,
        } => {
            w.raw("{\"t\":\"ref\",\"kind\":")?;
            w.str(kind)?;
            if let Some(t) = target {
                w.raw(",\"ref\":")?;
                w.str(t)?;
            }
            if let Some(l) = label {
                w.raw(",\"label\":")?;
                w.str(l)?;
            }
            if *self_head {
                w.raw(",\"head\":true")?;
            }
            w.raw(",\"c\":")?;
            write_nodes(w, children)?;
            w.raw("}")
        }
        DocNode::Cite { label, target } => {
            w.raw("{\"t\":\"cite\",\"label\":")?;
            w.str(label)?;
            if let Some(t) = target {
                w.raw(",\"ref\":")?;
                w.str(t)?;
            }
            w.raw("}")
        }
    }
}

fn write_proof_steps<W: Write>(w: &mut JsonWriter<W>, steps: &[ProofStepIr]) -> io::Result<()> {
    w.raw("[")?;
    for (idx, s) in steps.iter().enumerate() {
        if idx > 0 {
            w.raw(",")?;
        }
        match s {
            ProofStepIr::Para(c) => {
                w.raw("{\"k\":\"p\",\"c\":")?;
                write_nodes(w, c)?;
                w.raw("}")?;
            }
            ProofStepIr::Sub { head, steps } => {
                w.raw("{\"k\":\"sub\",\"head\":")?;
                write_nodes(w, head)?;
                w.raw(",\"steps\":")?;
                write_proof_steps(w, steps)?;
                w.raw("}")?;
            }
            ProofStepIr::Calc { head, rows } => {
                w.raw("{\"k\":\"calc\",\"head\":")?;
                write_nodes(w, head)?;
                w.raw(",\"rows\":[")?;
                for (r_idx, r) in rows.iter().enumerate() {
                    if r_idx > 0 {
                        w.raw(",")?;
                    }
                    w.raw("{\"lhs\":")?;
                    write_nodes(w, &r.lhs)?;
                    w.raw(",\"rel\":")?;
                    write_nodes(w, &r.rel)?;
                    w.raw(",\"rhs\":")?;
                    write_nodes(w, &r.rhs)?;
                    w.raw(",\"just\":")?;
                    write_nodes(w, &r.just)?;
                    w.raw("}")?;
                }
                w.raw("]}")?;
            }
            ProofStepIr::Omitted => {
                w.raw("{\"k\":\"omitted\"}")?;
            }
        }
    }
    w.raw("]")
}

fn write_str_set<W: Write>(w: &mut JsonWriter<W>, set: &BTreeSet<String>) -> io::Result<()> {
    w.raw("[")?;
    for (idx, s) in set.iter().enumerate() {
        if idx > 0 {
            w.raw(",")?;
        }
        w.str(s)?;
    }
    w.raw("]")
}

fn write_heads<W: Write>(w: &mut JsonWriter<W>, heads: &[notation::Head]) -> io::Result<()> {
    w.raw("[")?;
    for (i, h) in heads.iter().enumerate() {
        if i > 0 {
            w.raw(",")?;
        }
        let family = match h.kind {
            notation::HeadKind::Math(_) => "math",
            notation::HeadKind::Prose(_) => "phrase",
        };
        w.raw("{")?;
        w.kv_str("kind", family, true)?;
        w.kv_str("cat", h.kind.name(), false)?;
        w.kv_str("m", &h.marker, false)?;
        w.kv_usize("arity", h.params.len(), false)?;
        w.raw(",\"params\":[")?;
        for (j, param) in h.params.iter().enumerate() {
            if j > 0 {
                w.raw(",")?;
            }
            match param {
                Some(name) => w.str(name)?,
                None => w.raw("null")?,
            }
        }
        w.raw("]")?;
        w.kv_usize("line", h.location.line, false)?;
        w.kv_usize("column", h.location.column, false)?;
        w.raw("}")?;
    }
    w.raw("]")
}

pub(super) fn write_module_item<W: Write>(
    w: &mut JsonWriter<W>,
    item: &ModuleItemIr,
) -> io::Result<()> {
    match item {
        ModuleItemIr::Heading {
            level,
            id,
            text,
            line,
        } => {
            w.raw("{\"item\":\"heading\",\"level\":")?;
            w.u8(*level)?;
            w.kv_str("id", id, false)?;
            w.kv_str("text", text, false)?;
            w.kv_usize("line", *line, false)?;
            w.raw("}")
        }
        ModuleItemIr::Narrative { text, line } => {
            w.raw("{\"item\":\"narrative\"")?;
            w.kv_str("text", text, false)?;
            w.kv_usize("line", *line, false)?;
            w.raw("}")
        }
        ModuleItemIr::Decl(d) => {
            w.raw("{\"item\":\"decl\"")?;
            w.kv_str("id", &d.id, false)?;
            w.kv_str("marker", &d.marker, false)?;
            w.kv_str("kind", d.kind, false)?;
            w.raw(",\"title\":")?;
            match &d.title {
                Some(t) => w.str(t)?,
                None => w.raw("null")?,
            }
            w.kv_usize("line", d.line, false)?;
            w.raw(",\"heads\":")?;
            write_heads(w, &d.heads)?;
            w.raw(",\"statement\":")?;
            write_nodes(w, &d.statement)?;
            w.raw(",\"proof\":")?;
            write_proof_steps(w, &d.proof)?;
            w.kv_bool("has_proof", d.has_proof, false)?;
            w.raw(",\"statement_refs\":")?;
            write_str_set(w, &d.statement_refs)?;
            w.raw(",\"proof_refs\":")?;
            write_str_set(w, &d.proof_refs)?;
            w.kv_str("source_tex", &d.source_tex, false)?;
            w.raw(",\"proof_source_tex\":")?;
            match &d.proof_source_tex {
                Some(ps) => w.str(ps)?,
                None => w.raw("null")?,
            }
            w.raw(",\"vars\":[")?;
            for (i, v) in d.vars.iter().enumerate() {
                if i > 0 {
                    w.raw(",")?;
                }
                w.raw("{")?;
                w.kv_str("id", &v.id, true)?;
                w.kv_str("name", &v.name, false)?;
                w.kv_str("role", v.role, false)?;
                w.raw(",\"desc\":")?;
                write_nodes(w, &v.scope_desc)?;
                w.raw("}")?;
            }
            w.raw("],\"sub_decls\":[")?;
            for (i, sd) in d.sub_decls.iter().enumerate() {
                if i > 0 {
                    w.raw(",")?;
                }
                w.raw("{")?;
                w.kv_str("id", &sd.id, true)?;
                w.kv_str("marker", &sd.marker, false)?;
                w.kv_str("kind", sd.kind, false)?;
                w.raw(",\"statement\":")?;
                write_nodes(w, &sd.statement)?;
                w.raw("}")?;
            }
            w.raw("]}")
        }
    }
}
