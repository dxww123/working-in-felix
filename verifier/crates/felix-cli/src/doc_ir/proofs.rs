use super::*;

impl LowerCtx<'_> {
    fn lower_justification(&mut self, just: &Justification) -> Vec<DocNode> {
        let emit_cites = |ctx: &mut Self, markers: &[Marker]| -> Vec<DocNode> {
            let mut out = Vec::new();
            for (i, m) in markers.iter().enumerate() {
                if i > 0 {
                    out.push(DocNode::Txt(", ".to_string()));
                }
                let target = ctx.record_ref(ctx.syms.resolve_marker(&m.0));
                out.push(DocNode::Cite {
                    label: m.0.clone(),
                    target,
                });
            }
            out
        };
        match just {
            Justification::Implicit => Vec::new(),
            Justification::Assumption => vec![
                DocNode::Txt(" ".to_string()),
                kw("by assumption", "builtin#by_assumption"),
            ],
            Justification::Definition => vec![
                DocNode::Txt(" ".to_string()),
                kw("by definition", "builtin#by_definition"),
            ],
            Justification::Notion => vec![
                DocNode::Txt(" ".to_string()),
                kw("by notion", "builtin#by_notion"),
            ],
            Justification::SetExt => vec![
                DocNode::Txt(" ".to_string()),
                kw("by set extensionality", "builtin#by_setext"),
            ],
            Justification::StructureExt => vec![
                DocNode::Txt(" ".to_string()),
                kw("by structure extensionality", "builtin#by_structext"),
            ],
            Justification::Extensionality => vec![
                DocNode::Txt(" ".to_string()),
                kw("by extensionality", "builtin#by_ext"),
            ],
            Justification::Auto(None) => vec![
                DocNode::Txt(" ".to_string()),
                kw("by auto", "builtin#by_auto"),
            ],
            Justification::Auto(Some(ms)) if ms.is_empty() => vec![
                DocNode::Txt(" ".to_string()),
                kw("by auto", "builtin#by_auto"),
            ],
            Justification::Auto(Some(ms)) => {
                let mut out = vec![
                    DocNode::Txt(" ".to_string()),
                    kw("by auto using", "builtin#by_auto"),
                    DocNode::Txt(" ".to_string()),
                ];
                out.extend(emit_cites(self, ms));
                out
            }
            Justification::ObviousReferences(ms) if ms.is_empty() => vec![
                DocNode::Txt(" ".to_string()),
                kw("by obvious", "builtin#by_obvious"),
            ],
            Justification::ObviousReferences(ms) => {
                let mut out = vec![
                    DocNode::Txt(" ".to_string()),
                    kw("by obvious using", "builtin#by_obvious"),
                    DocNode::Txt(" ".to_string()),
                ];
                out.extend(emit_cites(self, ms));
                out
            }
        }
    }

    fn lower_calc_quant(&mut self, q: &CalcQuantifier) -> Vec<DocNode> {
        let mut out = vec![
            kw("For all", "builtin#forall"),
            DocNode::Txt(" ".to_string()),
        ];
        let m = self.bind_vars_with_bound(&q.vars, &q.bound, "Calculation variable (∀)");
        out.push(DocNode::Math(m));
        if let Some(st) = &q.such_that {
            out.push(DocNode::Txt(" ".to_string()));
            out.push(kw("such that", "builtin#such_that"));
            out.push(DocNode::Txt(" ".to_string()));
            out.extend(self.lower_stmt(st));
        }
        out.push(DocNode::Txt(":".to_string()));
        out
    }

    pub(super) fn lower_proof(&mut self, proof: &Proof, out: &mut Vec<ProofStepIr>) {
        self.nested(|ctx| {
            let mut current = proof;
            while let Some(rest) = ctx.lower_step(current, out) {
                if ctx.remaining.is_none() {
                    break;
                }
                current = rest;
            }
        });
    }

    // Return the next step in this scope. Only a proper subproof re-enters
    // lower_proof and consumes another level of nesting.
    fn lower_step<'p>(
        &mut self,
        proof: &'p Proof,
        out: &mut Vec<ProofStepIr>,
    ) -> Option<&'p Proof> {
        match proof {
            Proof::Omitted(_) => out.push(ProofStepIr::Omitted),
            Proof::QedEnd(end, just) => {
                let mut line = Vec::new();
                match end {
                    ProofEnd::Ordinary(_) => line.push(kw("Follows", "builtin#follows")),
                    ProofEnd::Witness(_, wits) => {
                        line.push(kw("Witness", "builtin#witness"));
                        line.push(DocNode::Txt(" ".to_string()));
                        let mut m = Vec::new();
                        for (i, w) in wits.iter().enumerate() {
                            if i > 0 {
                                m.push(sym(",", None));
                            }
                            m.extend(self.lower_typed_expr_math(w));
                        }
                        line.push(DocNode::Math(m));
                    }
                }
                line.extend(self.lower_justification(just));
                line.push(DocNode::Txt(".".to_string()));
                out.push(ProofStepIr::Para(line));
            }
            Proof::Contradiction(_, just) => {
                let mut line = vec![kw("Contradiction", "builtin#contradiction")];
                line.extend(self.lower_justification(just));
                line.push(DocNode::Txt(".".to_string()));
                out.push(ProofStepIr::Para(line));
            }
            Proof::ByCase(_, cases) => {
                for case in cases {
                    self.vars.push_scope();
                    let mut head = vec![kw("Case", "builtin#case"), DocNode::Txt(" ".to_string())];
                    head.extend(self.lower_stmt(&case.case_of));
                    head.push(DocNode::Txt(".".to_string()));
                    let mut steps = Vec::new();
                    self.lower_proof(&case.proof, &mut steps);
                    self.vars.pop_scope();
                    out.push(ProofStepIr::Sub { head, steps });
                }
            }
            Proof::ByContradiction(_, inner) => {
                self.vars.push_scope();
                let head = vec![kw("Proof by contradiction.", "builtin#contradiction")];
                let mut steps = Vec::new();
                self.lower_proof(inner, &mut steps);
                self.vars.pop_scope();
                out.push(ProofStepIr::Sub { head, steps });
            }
            Proof::BySetInduction(_, opt_term, inner) => {
                self.vars.push_scope();
                let mut head = vec![kw("Proof by ∈-induction", "builtin#by_set_ind")];
                if let Some(t) = opt_term {
                    head.push(DocNode::Txt(" on ".to_string()));
                    head.extend(self.lower_term(t));
                }
                head.push(DocNode::Txt(".".to_string()));
                let mut steps = Vec::new();
                self.lower_proof(inner, &mut steps);
                self.vars.pop_scope();
                out.push(ProofStepIr::Sub { head, steps });
            }
            Proof::ByOrdInduction(_, inner) => {
                self.vars.push_scope();
                let head = vec![kw("Proof by ordinal induction.", "builtin#by_ord_ind")];
                let mut steps = Vec::new();
                self.lower_proof(inner, &mut steps);
                self.vars.pop_scope();
                out.push(ProofStepIr::Sub { head, steps });
            }
            Proof::ByStructuralInduction(_, var, cases) => {
                let v_m = self.var_ref_math(var);
                let head = vec![
                    kw("Proof by structural induction on", "builtin#by_struct_ind"),
                    DocNode::Txt(" ".to_string()),
                    v_m,
                    DocNode::Txt(".".to_string()),
                ];
                let mut steps = Vec::new();
                for nc in cases {
                    self.vars.push_scope();
                    let c_head = vec![
                        kw("Case", "builtin#case"),
                        DocNode::Txt(format!(" {}.", nc.name)),
                    ];
                    let mut c_steps = Vec::new();
                    self.lower_proof(&nc.proof, &mut c_steps);
                    self.vars.pop_scope();
                    steps.push(ProofStepIr::Sub {
                        head: c_head,
                        steps: c_steps,
                    });
                }
                out.push(ProofStepIr::Sub { head, steps });
            }
            Proof::Assume(loc, stmt, rest) => {
                let mut cursor = proof;
                let consecutive = std::iter::from_fn(|| match cursor {
                    Proof::Assume(pos, part, next) if pos == loc => {
                        cursor = next;
                        Some(part)
                    }
                    _ => None,
                });
                let restored = lists::rejoin(self.lists, consecutive);
                let mut rest = rest.as_ref();
                let stmt = if let Some((joined, n)) = &restored {
                    for _ in 1..*n {
                        let Proof::Assume(_, _, next) = rest else {
                            unreachable!()
                        };
                        rest = next;
                    }
                    joined
                } else {
                    stmt
                };
                let s_nodes = self.lower_stmt(stmt);
                self.record_suppose_var_hint(stmt, &s_nodes);
                let mut line = vec![
                    kw("Assume", "builtin#assume"),
                    DocNode::Txt(" ".to_string()),
                ];
                line.extend(s_nodes);
                line.push(DocNode::Txt(".".to_string()));
                out.push(ProofStepIr::Para(line));
                return Some(rest);
            }
            Proof::Fix(_, binders, guard, rest) => {
                let mut line = vec![kw("Fix", "builtin#fix"), DocNode::Txt(" ".to_string())];
                for (i, b) in binders.iter().enumerate() {
                    if i > 0 {
                        line.push(DocNode::Txt(", ".to_string()));
                    }
                    match b {
                        FixBinder::Symbolic(vs, bound) => {
                            let m = self.bind_vars_with_bound(vs, bound, "Fixed variable (Fix)");
                            line.push(DocNode::Math(m));
                        }
                        FixBinder::Typed(vs, ty) => {
                            let m = self.bind_vars_with_type(vs, ty, "Fixed variable (Fix)");
                            line.push(DocNode::Math(m));
                        }
                    }
                }
                if let Some(g) = guard {
                    line.push(DocNode::Txt(" ".to_string()));
                    line.push(kw("such that", "builtin#such_that"));
                    line.push(DocNode::Txt(" ".to_string()));
                    line.extend(self.lower_stmt(g));
                }
                line.push(DocNode::Txt(".".to_string()));
                out.push(ProofStepIr::Para(line));
                return Some(rest);
            }
            Proof::Calc(_, opt_q, calc, rest) => {
                self.vars.push_scope();
                let head = match opt_q {
                    Some(q) => self.lower_calc_quant(q),
                    None => vec![kw("Calculation.", "builtin#calc")],
                };
                let mut rows = Vec::new();
                match calc {
                    Calc::RelationCalculation(first, links) => {
                        let mut prev = vec![DocNode::Math(self.lower_expr(first))];
                        for (i, link) in links.iter().enumerate() {
                            let lhs = if i == 0 { prev } else { Vec::new() };
                            let rel = vec![DocNode::Math(vec![
                                self.lower_relation(&link.relation, link.sign)
                            ])];
                            let rhs = vec![DocNode::Math(self.lower_expr(&link.rhs))];
                            let just = self.lower_justification(&link.justification);
                            rows.push(CalcRowIr {
                                lhs,
                                rel,
                                rhs,
                                just,
                            });
                            prev = Vec::new();
                        }
                    }
                    Calc::Biconditionals(first, links) => {
                        let mut prev = vec![DocNode::Math(self.lower_formula_math(first))];
                        for (i, (rhs_f, j)) in links.iter().enumerate() {
                            let lhs = if i == 0 { prev } else { Vec::new() };
                            let rel = vec![DocNode::Math(vec![sym("⇔", Some("builtin#iff"))])];
                            let rhs = vec![DocNode::Math(self.lower_formula_math(rhs_f))];
                            let just = self.lower_justification(j);
                            rows.push(CalcRowIr {
                                lhs,
                                rel,
                                rhs,
                                just,
                            });
                            prev = Vec::new();
                        }
                    }
                }
                self.vars.pop_scope();
                out.push(ProofStepIr::Calc { head, rows });
                return Some(rest);
            }
            Proof::TakeVar(_, vars, bound, stmt, just, rest) => {
                let mut line = vec![kw("Take", "builtin#take"), DocNode::Txt(" ".to_string())];
                let m = self.bind_vars_with_bound(vars, bound, "Witness variable (Take)");
                line.push(DocNode::Math(m));
                line.push(DocNode::Txt(" ".to_string()));
                line.push(kw("such that", "builtin#such_that"));
                line.push(DocNode::Txt(" ".to_string()));
                line.extend(self.lower_stmt(stmt));
                line.extend(self.lower_justification(just));
                line.push(DocNode::Txt(".".to_string()));
                out.push(ProofStepIr::Para(line));
                return Some(rest);
            }
            Proof::TakeTyped(_, vars, ty, stmt, just, rest) => {
                let mut line = vec![kw("Take", "builtin#take"), DocNode::Txt(" ".to_string())];
                let m = self.bind_vars_with_type(vars, ty, "Witness variable (Take)");
                line.push(DocNode::Math(m));
                line.push(DocNode::Txt(" ".to_string()));
                line.push(kw("such that", "builtin#such_that"));
                line.push(DocNode::Txt(" ".to_string()));
                line.extend(self.lower_stmt(stmt));
                line.extend(self.lower_justification(just));
                line.push(DocNode::Txt(".".to_string()));
                out.push(ProofStepIr::Para(line));
                return Some(rest);
            }
            Proof::TakeNoun(_, np, just, rest) => {
                let mut line = vec![kw("Take", "builtin#take"), DocNode::Txt(" ".to_string())];
                line.extend(self.lower_noun_phrase_binding(
                    np,
                    false,
                    true,
                    Some("Witness variable (Take)"),
                ));
                line.extend(self.lower_justification(just));
                line.push(DocNode::Txt(".".to_string()));
                out.push(ProofStepIr::Para(line));
                return Some(rest);
            }
            Proof::Have(_, stmt, just, rest) => {
                let mut line = self.lower_stmt(stmt);
                line.extend(self.lower_justification(just));
                line.push(DocNode::Txt(".".to_string()));
                out.push(ProofStepIr::Para(line));
                return Some(rest);
            }
            Proof::Since(_, premise, j1, _, concl, j2, rest) => {
                let mut line = vec![kw("Since", "builtin#since"), DocNode::Txt(" ".to_string())];
                line.extend(self.lower_stmt(premise));
                line.extend(self.lower_justification(j1));
                line.push(DocNode::Txt(", ".to_string()));
                line.extend(self.lower_stmt(concl));
                line.extend(self.lower_justification(j2));
                line.push(DocNode::Txt(".".to_string()));
                out.push(ProofStepIr::Para(line));
                return Some(rest);
            }
            Proof::Suffices(_, stmt, just, rest) => {
                let mut line = vec![
                    kw("It suffices to show", "builtin#suffices"),
                    DocNode::Txt(" ".to_string()),
                ];
                line.extend(self.lower_stmt(stmt));
                line.extend(self.lower_justification(just));
                line.push(DocNode::Txt(".".to_string()));
                out.push(ProofStepIr::Para(line));
                return Some(rest);
            }
            Proof::Subclaim(_, stmt, sub, rest) => {
                let mut head = vec![kw("Show", "builtin#show"), DocNode::Txt(" ".to_string())];
                head.extend(self.lower_stmt(stmt));
                head.push(DocNode::Txt(".".to_string()));
                self.vars.push_scope();
                let mut steps = Vec::new();
                self.lower_proof(sub, &mut steps);
                self.vars.pop_scope();
                out.push(ProofStepIr::Sub { head, steps });
                return Some(rest);
            }
            Proof::Define(_, var, expr, rest) => {
                let e_nodes = self.lower_expr(expr);
                let mut d = vec![plain_var_node(var, None), sym("=", Some("builtin#eq"))];
                d.extend(e_nodes.clone());
                let v = self.bind_var_node(var, "Local definition (Let)", vec![DocNode::Math(d)]);
                let mut m = vec![v, sym("=", Some("builtin#eq"))];
                m.extend(e_nodes);
                out.push(ProofStepIr::Para(vec![
                    kw("Let", "builtin#let"),
                    DocNode::Txt(" ".to_string()),
                    DocNode::Math(m),
                    DocNode::Txt(".".to_string()),
                ]));
                return Some(rest);
            }
            Proof::DefineTyped(_, var, ty, body, rest) => {
                let ty_s = Self::format_type(ty);
                let b_nodes = self.lower_typed_expr_math(body);
                let mut d = vec![
                    plain_var_node(var, None),
                    sym(":", Some("builtin#type_ann")),
                    DocNode::Type(ty_s.clone()),
                    sym("≔", Some("builtin#stands_for")),
                ];
                d.extend(b_nodes.clone());
                let v = self.bind_var_node(var, "Local definition (Let)", vec![DocNode::Math(d)]);
                let mut m = vec![
                    v,
                    sym(":", Some("builtin#type_ann")),
                    DocNode::Type(ty_s),
                    sym("≔", Some("builtin#stands_for")),
                ];
                m.extend(b_nodes);
                out.push(ProofStepIr::Para(vec![
                    kw("Let", "builtin#let"),
                    DocNode::Txt(" ".to_string()),
                    DocNode::Math(m),
                    DocNode::Txt(".".to_string()),
                ]));
                return Some(rest);
            }
            Proof::DefineFunction(_, fname, arg, dom, _, body, rest) => {
                let dom_nodes = self.lower_expr(dom);
                let mut f_desc = vec![DocNode::Txt("Local function on ".to_string())];
                f_desc.push(DocNode::Math(dom_nodes.clone()));
                let fv = self.bind_var_node(fname, "Local function (Define)", f_desc);
                self.vars.push_scope();
                let mut a_desc = vec![plain_var_node(arg, None), sym("∈", Some("builtin#elem"))];
                a_desc.extend(dom_nodes.clone());
                let av = self.bind_var_node(arg, "Function argument", vec![DocNode::Math(a_desc)]);
                let body_nodes = self.lower_expr(body);
                let av2 = self.var_ref_node(arg);
                self.vars.pop_scope();
                let mut m = vec![
                    fv,
                    DocNode::Fence {
                        left: "(".to_string(),
                        right: ")".to_string(),
                        target: None,
                        children: vec![av],
                    },
                    sym("=", Some("builtin#eq")),
                ];
                m.extend(body_nodes);
                let mut dm = vec![av2, sym("∈", Some("builtin#elem"))];
                dm.extend(dom_nodes);
                out.push(ProofStepIr::Para(vec![
                    kw("Define", "builtin#define"),
                    DocNode::Txt(" ".to_string()),
                    DocNode::Math(m),
                    DocNode::Txt(" ".to_string()),
                    kw("for", "builtin#forall"),
                    DocNode::Txt(" ".to_string()),
                    DocNode::Math(dm),
                    DocNode::Txt(".".to_string()),
                ]));
                return Some(rest);
            }
            Proof::DefineFunctionLocal(_, fname, arg, dom, _, _, cases, rest) => {
                let dom_nodes = self.lower_expr(dom);
                let mut f_desc = vec![DocNode::Txt("Piecewise local function on ".to_string())];
                f_desc.push(DocNode::Math(dom_nodes.clone()));
                let fv = self.bind_var_math(fname, "Local function (Define)", f_desc);
                let mut line = vec![
                    kw("Define", "builtin#define"),
                    DocNode::Txt(" ".to_string()),
                    fv,
                    DocNode::Txt(" on ".to_string()),
                    DocNode::Math(dom_nodes.clone()),
                    DocNode::Txt(" by ".to_string()),
                ];
                for (i, (val, cond)) in cases.iter().enumerate() {
                    if i > 0 {
                        line.push(DocNode::Txt("; ".to_string()));
                    }
                    self.vars.push_scope();
                    let mut a_desc =
                        vec![plain_var_node(arg, None), sym("∈", Some("builtin#elem"))];
                    a_desc.extend(dom_nodes.clone());
                    let av =
                        self.bind_var_node(arg, "Function argument", vec![DocNode::Math(a_desc)]);
                    let val_nodes = self.lower_expr(val);
                    let cond_nodes = self.lower_formula_math(cond);
                    let f_ref = self.var_ref_node(fname);
                    self.vars.pop_scope();
                    let mut m = vec![
                        f_ref,
                        DocNode::Fence {
                            left: "(".to_string(),
                            right: ")".to_string(),
                            target: None,
                            children: vec![av],
                        },
                        sym("=", Some("builtin#eq")),
                    ];
                    m.extend(val_nodes);
                    line.push(DocNode::Math(m));
                    line.push(DocNode::Txt(" ".to_string()));
                    line.push(kw("if", "builtin#implies"));
                    line.push(DocNode::Txt(" ".to_string()));
                    line.push(DocNode::Math(cond_nodes));
                }
                line.push(DocNode::Txt(".".to_string()));
                out.push(ProofStepIr::Para(line));
                return Some(rest);
            }
        }
        None
    }
}
