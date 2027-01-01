//! Check published terms rather than comparing two successful proof searches.
use super::*;

fn checked(src: &str) -> Result<ModuleDriver, CheckingError> {
    let mut driver = ModuleDriver::new();
    driver.check_blocks(&parse_test_blocks(src), false)?;
    Ok(driver)
}

fn statement(prefix: &str, body: &str) -> CanonicalTerm<GlobalId> {
    let text = format!(
        r"{prefix}
        \begin{{axiom}}\label{{result}} {body} \end{{axiom}}"
    );
    let driver = checked(&text).unwrap_or_else(|e| panic!("{text}\n{e:?}"));
    driver.facts().get("result").unwrap().term().clone()
}

#[test]
fn free_variable_and_explicit_constant_have_different_identities() {
    let prefix = r"\begin{definition}\label{x} $\probe=\emptyset$. \end{definition}";
    let free = statement(prefix, "$x=x$.");
    let bound = CanonicalTerm::Bound(0);
    assert_eq!(
        free,
        CanonicalTerm::forall(
            CoreType::Set,
            CanonicalTerm::eq_term(CoreType::Set, bound.clone(), bound)
        )
    );
    assert_eq!(free, statement(&prefix.replace("{x}", "{other}"), "$x=x$."));
    assert!(matches!(statement(prefix, r"$\probe=\probe$."),
        CanonicalTerm::Eq(_, ref a, ref b) if a == b && matches!(a.as_ref(), CanonicalTerm::Global(_))));
}

#[test]
fn both_forms_select_the_actual_binary_command() {
    let prefix = r"
        \begin{definition}\label{space} $\funs{A}{B}=\emptyset$. \end{definition}
        \begin{definition}\label{funs} $\unrelated{A}{B}=B$. \end{definition}
        \begin{definition}\label{evaluation} $\apply{f}{x}=x$. \end{definition}";
    assert_eq!(
        statement(prefix, r"$f:A\to B$."),
        statement(prefix, r"$f\in\funs{A}{B}$.")
    );
    assert_eq!(
        statement(prefix, r"$f(x)=x$."),
        statement(prefix, r"$\apply{f}{x}=x$.")
    );
}

#[test]
fn erased_set_subjects_check_before_grouping_aliasing_and_negation() {
    for body in [
        r"$\Apply{\emptyset}{\emptyset}$ is a set.",
        r"$\fun{x:\Set}{x}$ is a set.",
        r"$\emptyset$ and $\Apply{\emptyset}{\emptyset}$ are sets.",
        r"$\Apply{\emptyset}{\emptyset}$ is a set $y$ such that $y=y$.",
        r"$\fun{x:\Set}{x}$ is not a set.",
    ] {
        let text = format!(r"\begin{{axiom}}\label{{bad}} {body} \end{{axiom}}");
        assert!(
            matches!(
                checked(&text),
                Err(CheckingError::Elaboration(ElaborationError::CoreCheck(_)))
            ),
            "{body}"
        );
    }
    assert_eq!(
        statement("", r"$\emptyset$ is a set."),
        CanonicalTerm::Truth
    );
}

const FAMILY: &str = r"
\begin{definition}\label{family}
    $\Bind{2}{\FamilyOver}:\Set\to(\Set\to\Set)\to\Set
        = \fun{A:\Set}{\fun{F:\Set\to\Set}{\{(i,\Apply{F}{i})\mid i\in A\}}}$.
\end{definition}";

#[test]
fn bindings_match_explicit_lambdas_even_under_an_outer_index() {
    let implicit = statement(
        FAMILY,
        r"$\FamilyOver{A}{i}{(i,y)}=\FamilyOver{A}{i}{(i,y)}$.",
    );
    let explicit = statement(
        FAMILY,
        r"$\Apply{\FamilyOver}{A,\fun{j:\Set}{(j,y)}}=\Apply{\FamilyOver}{A,\fun{k:\Set}{(k,y)}}$.",
    );
    assert_eq!(implicit, explicit);
    assert_eq!(
        statement(
            FAMILY,
            r"$\FamilyOver{A}{j}{\FamilyOver{(j,B)}{i}{(j,i)}}=\emptyset$."
        ),
        statement(
            FAMILY,
            r"$\Apply{\FamilyOver}{A,\fun{x:\Set}{\Apply{\FamilyOver}{(x,B),\fun{z:\Set}{(x,z)}}}}=\emptyset$."
        )
    );
    for body in [
        r"$\FamilyOver{i}{i}{i}=\emptyset$.",
        r"$\FamilyOver{A}{i}{\FamilyOver{B}{i}{i}}=\emptyset$.",
    ] {
        let src = format!(r"{FAMILY} \begin{{axiom}}\label{{bad}} {body} \end{{axiom}}");
        assert!(
            matches!(checked(&src), Err(CheckingError::Elaboration(_))),
            "{body}"
        );
    }
}

#[test]
fn predicate_binding_uses_the_checked_predicate_type() {
    let prefix = r"\begin{definition}\label{all_over}
        $\Bind{1}{\AllOver}:\Set\to(\Set\to\Prop)\to\Prop
           =\fun{A:\Set}{\fun{P:\Set\to\Prop}{\forall x\in A.\Apply{P}{x}}}$.
        \end{definition}";
    assert_eq!(
        statement(prefix, r"$\AllOver{x}{A}{x=x}$."),
        statement(prefix, r"$\Apply{\AllOver}{A,\fun{y:\Set}{y=y}}$.")
    );
}

const CARRIER: &str = r"
    \begin{struct}\label{packet}
        A packet $G$ is a onesorted structure.
    \end{struct}
    \begin{abbreviation}\label{reverse}
        $S \owns x$ iff $x\in S$.
    \end{abbreviation}";

#[test]
fn conjunction_lists_publish_the_same_terms_as_textual_and() {
    for env in ["enumerate", "itemize"] {
        let list = format!(r"\begin{{{env}}}\item $x=y$ \item $y=z$ \item $x=z$\end{{{env}}}");
        for template in [
            "For all $x,y,z$ we have @.",
            "There exists $y$ such that @.",
            "Suppose @. Then $x=z$.",
        ] {
            let claim = |body: &str| statement("", &template.replace('@', body));
            assert_eq!(
                claim(&list),
                claim("$x=y$ and $y=z$ and $x=z$"),
                "{env} {template}"
            );
        }
    }

    // Earlier assumptions supply structure evidence for the following ones.
    assert_eq!(
        statement(
            CARRIER,
            r"Let $G,x$ be sets. Suppose \begin{itemize}\item $G$ is a packet \item $x\in G$\end{itemize}. Then $x\in G$."
        ),
        statement(
            CARRIER,
            r"Let $G,x$ be sets. Suppose $G$ is a packet and $x\in\carrier[G]$. Then $x\in\carrier[G]$."
        )
    );
}

#[test]
fn conjunction_lists_preserve_item_scope() {
    let list = r"\begin{enumerate}
        \item if $x=y$ then $y=z$
        \item \begin{itemize}\item $x=z$ \item $x=x$\end{itemize}
    \end{enumerate}.";
    assert_eq!(
        statement("", list),
        statement("", "(if $x=y$ then $y=z$) and ($x=z$ and $x=x$).")
    );
    assert_ne!(
        statement("", list),
        statement("", "If $x=y$ then $y=z$ and ($x=z$ and $x=x$).")
    );
}

#[test]
fn conjunction_lists_define_a_single_predicate() {
    let fact = |body: &str| {
        let src = format!(
            r"\begin{{definition}}\label{{mutual}} $x \mutual y$ iff {body}. \end{{definition}}"
        );
        checked(&src)
            .unwrap()
            .facts()
            .get("mutual")
            .unwrap()
            .term()
            .clone()
    };
    assert_eq!(
        fact(r"\begin{itemize}\item $x\in y$ \item $y\in x$\end{itemize}"),
        fact(r"$x\in y$ and $y\in x$")
    );
}

#[test]
fn every_membership_spelling_projects_the_same_carrier() {
    for (implicit, explicit) in [
        (r"$x\in G$.", r"$x\in\carrier[G]$."),
        (r"$x\notin G$.", r"$x\notin\carrier[G]$."),
        (
            r"Let $x$ be a set. Then $G\owns x$.",
            r"Let $x$ be a set. Then $x\in\carrier[G]$.",
        ),
        (
            r"Let $x\in G$. Then $x=x$.",
            r"Let $x\in\carrier[G]$. Then $x=x$.",
        ),
        (
            r"For all $x,y\in G$ we have $x=y$.",
            r"For all $x,y\in\carrier[G]$ we have $x=y$.",
        ),
        (
            r"$x$ is an element of $G$.",
            r"$x$ is an element of $\carrier[G]$.",
        ),
        (
            r"$\{x\in G\mid x=x\} = G$.",
            r"$\{x\in\carrier[G]\mid x=x\}=G$.",
        ),
        (
            r"$\{(x,x)\mid x\in G\}=G$.",
            r"$\{(x,x)\mid x\in\carrier[G]\}=G$.",
        ),
        (r"$x\in G=H$.", r"$x\in\carrier[G]$ and $G=H$."),
    ] {
        let claim = |s: &str| statement(CARRIER, &format!("Let $G$ be a packet. {s}"));
        assert_eq!(claim(implicit), claim(explicit), "{implicit}");
    }
}

#[test]
fn later_structure_evidence_cannot_rewrite_an_earlier_guard() {
    let header = r"Let $G,x$ be sets. Suppose $x\in G$. Suppose $G$ is a packet.";
    let after = statement(CARRIER, &format!(r"{header} Then $x\in G$."));
    assert_eq!(
        after,
        statement(CARRIER, &format!(r"{header} Then $x\in\carrier[G]$."))
    );
    assert_ne!(
        after,
        statement(
            CARRIER,
            &format!(
                r"{} Then $x\in\carrier[G]$.",
                header.replace(r"x\in G", r"x\in\carrier[G]")
            )
        )
    );
    for body in [r"$\pow{G}=\pow{G}$.", r"$\unions{G}=\unions{G}$."] {
        let src = format!(
            r"{CARRIER} \begin{{axiom}}\label{{bad}} Let $G$ be a packet. {body} \end{{axiom}}"
        );
        assert!(matches!(
            checked(&src),
            Err(CheckingError::Elaboration(
                ElaborationError::StructureSoundness(_)
            ))
        ));
    }
}

#[test]
fn relational_replacement_needs_a_recipient_before_inspecting_its_body() {
    use felix_syntax::{Expr, Formula, Location, Stmt, VarSymbol};
    let loc = Location::anonymous(1, 1);
    let x = VarSymbol::named(loc.clone(), "x");
    let y = VarSymbol::named(loc.clone(), "y");
    let replacement = Expr::ReplacePred(
        loc,
        y,
        x.clone(),
        Box::new(Expr::Var(x.clone())),
        Box::new(Stmt::Formula(Formula::Expression(Box::new(Expr::Var(x))))),
    );
    let closure = ObjectClosure::new();
    let mut scope = ElaborationScope::default();
    let result = crate::elaboration::elaborate_expr_checked_with_env(
        &closure,
        &closure.global_typing(),
        &mut scope,
        &replacement,
        ElaborationEnv {
            allow_outer_replace_pred: true,
            ..Default::default()
        },
    );
    assert!(
        matches!(result, Err(ElaborationError::UnsupportedSyntax(msg))
        if msg.contains("functionality obligation collector"))
    );
    assert_eq!(scope.len(), 0);
}

#[test]
fn recursive_predicate_calls_follow_the_marker_even_when_a_command_shares_its_spelling() {
    use felix_syntax::{Expr, Formula, Location, Marker, PrefixPredicate, Stmt, VarSymbol};
    let loc = Location::anonymous(1, 1);
    let arg = VarSymbol::named(loc.clone(), "x");
    let recursive_value = VarSymbol::named(loc.clone(), "r");
    let values = BTreeMap::from([(arg.name_key(), recursive_value.clone())]);
    let call = |command: &str, label: &str| {
        Stmt::Formula(Formula::Predicate(
            loc.clone(),
            PrefixPredicate {
                command: command.into(),
                arity: 1,
            },
            Marker::from(label),
            vec![Expr::Var(arg.clone())],
        ))
    };
    let rewrite = |s: &Stmt, shadowed: &BTreeSet<_>| {
        crate::recursion_proofs::rewrite_branch_stmt("p", &[], &values, shadowed, s)
    };
    let other = call("p", "old");
    assert_eq!(rewrite(&other, &BTreeSet::new()).unwrap(), other);
    let this = call("new", "p");
    assert_eq!(
        rewrite(&this, &BTreeSet::new()).unwrap(),
        Stmt::Formula(Formula::Expression(Box::new(Expr::Var(recursive_value))))
    );
    assert!(rewrite(&this, &BTreeSet::from([arg.name_key()])).is_err());
}

#[test]
fn a_proved_structure_fact_changes_only_subsequent_membership() {
    let proof = r"\begin{proposition}\label{promote}
    Let $H$ be a packet.
    Let $G$ be a set.
    Suppose $G=H$.
    Suppose $a\in\carrier[G]$.
    Then $a\in\carrier[G]$.
\end{proposition}
\begin{proof}
    $G$ is a packet by \auto.
    $a\in G$ by assumption.
    Follows by assumption.
\end{proof}";
    let positive = checked(&format!("{CARRIER}{proof}")).unwrap();
    assert!(!positive.has_pending_obligations());
    let earlier_plain = proof.replace(r"a\in\carrier[G]", r"a\in G");
    assert!(matches!(
        checked(&format!("{CARRIER}{earlier_plain}")),
        Err(CheckingError::ProofStepMismatch(_))
    ));
}

#[test]
fn record_equality_transports_projected_membership_in_both_polarities() {
    let proof = r"\begin{proposition}\label{chain}
    Let $G,H$ be packets.
    Suppose $a\in\carrier[G]$ and $G=H$.
    Then $a\in H$.
\end{proposition}
\begin{proof}
    \begin{align*}
        a
            &\in G
                \explanation{by assumption}
                \\
            &= H
                \explanation{by assumption}
    \end{align*}
\end{proof}";
    for source in [proof.to_string(), proof.replace(r"\in", r"\notin")] {
        let checked = checked(&format!("{CARRIER}{source}")).unwrap();
        assert!(!checked.has_pending_obligations());
    }
}
