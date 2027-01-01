use super::*;
use crate::declaration::tests::{boot_driver_with_prelude, check_snippet};

const PACKET: &str = r#"
\begin{struct}\label{packet}
    A packet $G$ is a onesorted structure.
\end{struct}
\begin{abbreviation}\label{packet_over}
    $G \packetOver A$ iff $G$ is a packet and $\carrier[G]=A$.
\end{abbreviation}
"#;

#[test]
fn quantified_calc_projects_membership_in_the_condition_and_keeps_one_guard() {
    let (mut driver, mut lex) = boot_driver_with_prelude();
    check_snippet(&mut driver, &mut lex, PACKET).unwrap();
    // The final assumption must match the entire quantified calculation,
    // including the conjunction of its bound and its condition.
    let membership = r#"
\begin{lemma}\label{packet_membership}
    Let $A$ be a set.
    Then for all $G$ such that $G \packetOver A$ and $\emptyset\in\carrier[G]$
    we have $\emptyset\in\carrier[G]$.
\end{lemma}
\begin{proof}
    For all $G \packetOver A$ such that $\emptyset\in G$ we have
    \begin{align*}
        \emptyset &\in \carrier[G] \explanation{by assumption}
    \end{align*}
    Follows by assumption.
\end{proof}
"#;
    let negated = membership
        .replace(r"we have $\emptyset\in", r"we have $\emptyset\notin")
        .replace(r"&\in", r"&\notin");
    let error = check_snippet(&mut driver, &mut lex, &negated).unwrap_err();
    assert!(
        matches!(error, CheckingError::ProofStepMismatch(_)),
        "{error:?}"
    );
    check_snippet(&mut driver, &mut lex, membership).unwrap();
    check_snippet(
        &mut driver,
        &mut lex,
        r#"
\begin{lemma}\label{packet_siblings}
    Let $A$ be a set. Then $A=A$.
\end{lemma}
\begin{proof}
    For all $G,H \packetOver A$ such that $\emptyset\in G$ and $\emptyset\in H$ we have
    \begin{align*}
        \emptyset &\in H \explanation{by assumption}
    \end{align*}
    For all $G$ such that $\pow{G}=\pow{G}$ we have
    \begin{align*}
        A &= A
    \end{align*}
    Follows.
\end{proof}
"#,
    )
    .unwrap();
    assert!(driver.drain_emitted_requests().is_empty());
}

#[test]
fn quantified_calc_condition_requires_an_explicit_carrier_for_power_set() {
    let (mut driver, mut lex) = boot_driver_with_prelude();
    check_snippet(&mut driver, &mut lex, PACKET).unwrap();
    let lemma = r#"
\begin{lemma}\label{packet_power}
    Let $A$ be a set. Then $A=A$.
\end{lemma}
\begin{proof}
    For all $G \packetOver A$ such that $\pow{G}=\pow{G}$ we have
    \begin{align*}
        A &= A
    \end{align*}
    Follows.
\end{proof}
"#;
    let error = check_snippet(&mut driver, &mut lex, lemma).unwrap_err();
    assert!(
        matches!(
            error,
            CheckingError::Elaboration(ElaborationError::StructureSoundness(_))
        ),
        "{error:?}"
    );
    let projected = lemma.replace(r"\pow{G}", r"\pow{\carrier[G]}");
    // A bound may license membership projection without designating a
    // receiver for a bare field or resolving competing outer receivers.
    let bare = projected.replace(r"\carrier[G]", r"\carrier");
    let error = check_snippet(&mut driver, &mut lex, &bare).unwrap_err();
    assert!(
        matches!(error, CheckingError::Elaboration(ElaborationError::StructureSoundness(ref msg))
            if msg.contains("without an active structure receiver")),
        "{error:?}"
    );
    let ambiguous = bare.replace("Then $A=A$.", "Let $U,V$ be packets. Then $A=A$.");
    let error = check_snippet(&mut driver, &mut lex, &ambiguous).unwrap_err();
    assert!(
        matches!(error, CheckingError::Elaboration(ElaborationError::StructureSoundness(ref msg))
            if msg.contains("ambiguous")),
        "{error:?}"
    );
    check_snippet(&mut driver, &mut lex, &projected).unwrap();
    assert!(driver.drain_emitted_requests().is_empty());
}

#[test]
fn equality_transport_keeps_direction_sign_and_binders() {
    let (mut driver, mut lex) = boot_driver_with_prelude();
    check_snippet(
        &mut driver,
        &mut lex,
        r#"
\begin{abbreviation}\label{contains_element}
    $A\containsElement x$ iff $x\in A$.
\end{abbreviation}
\begin{lemma}\label{reverse_membership_transport}
    Suppose $A=B$ and $x\in B$ and $x=y$.
    Then $y\in A$.
\end{lemma}
\begin{proof}
    \begin{align*}
        A &= B \\
          &\containsElement x \\
          &= y
    \end{align*}
    Follows by assumption.
\end{proof}
\begin{lemma}\label{guarded_negative_transport}
    Suppose $A=B$.
    Then for every $x$ such that $x\notin A$ we have $x\notin B$.
\end{lemma}
\begin{proof}
    For every $x$ such that $x\notin A$ we have
    \begin{align*}
        x &\notin A \\
          &= B
    \end{align*}
    Follows.
\end{proof}
"#,
    )
    .unwrap();
    assert!(driver.drain_emitted_requests().is_empty());
}

#[test]
fn an_equality_which_ignores_an_operand_is_not_endpoint_equality() {
    let (mut driver, mut lex) = boot_driver_with_prelude();
    // Even an independently available conclusion cannot license composition.
    let error = check_snippet(
        &mut driver,
        &mut lex,
        r#"
\begin{abbreviation}\label{ignore_right}
    $x\ignoreRight y$ iff $x=x$.
\end{abbreviation}
\begin{lemma}\label{no_implicit_transport}
    Suppose $x\in A$ and $y\in A$.
    Then $x\in A$.
\end{lemma}
\begin{proof}
    \begin{align*}
        x &\ignoreRight y \\
          &\in A
    \end{align*}
\end{proof}
"#,
    )
    .unwrap_err();
    assert!(
        matches!(error, CheckingError::ProofStepMismatch(ref msg)
        if msg.contains("no composition theorem")),
        "{error:?}"
    );
}

#[test]
fn disequality_is_not_transitive_even_with_a_prefix() {
    let (mut driver, mut lex) = boot_driver_with_prelude();
    let error = check_snippet(
        &mut driver,
        &mut lex,
        r#"
\begin{lemma}\label{no_disequality_composition}
    Suppose $a\neq b$ and $b\neq c$.
    Then $a=a$.
\end{lemma}
\begin{proof}
    For all $u$
    \begin{align*}
        a &\neq b \\
          &\neq c
    \end{align*}
\end{proof}
"#,
    )
    .unwrap_err();
    assert!(
        matches!(error, CheckingError::ProofStepMismatch(ref msg)
        if msg.contains("no composition theorem")),
        "{error:?}"
    );
}

#[test]
fn composition_guards_use_only_the_initial_context_and_prefix() {
    let (mut driver, mut lex) = boot_driver_with_prelude();
    check_snippet(
        &mut driver,
        &mut lex,
        r#"
\begin{definition}\label{calc_same}
    $x\calcSame y$ iff $x=y$.
\end{definition}
\begin{composition}\label{guarded_same}
    Suppose $x\calcSame y$.
    Suppose $x\calcSame y\calcSame z$.
    Then $x\calcSame z$.
\end{composition}
\begin{proof}
    Follows by \obv{calc_same}.
\end{proof}
\begin{lemma}\label{prefix_guard_available}
    Suppose $y\calcSame z$.
    Then for all $x$ such that $x\calcSame y$ we have $x\calcSame z$.
\end{lemma}
\begin{proof}
    For all $x$ such that $x\calcSame y$ we have
    \begin{align*}
        x &\calcSame y \\
          &\calcSame z
    \end{align*}
    Follows.
\end{proof}
"#,
    )
    .unwrap();
    assert!(driver.drain_emitted_requests().is_empty());
    let error = check_snippet(
        &mut driver,
        &mut lex,
        r#"
\begin{lemma}\label{displayed_edge_cannot_supply_guard}
    Suppose $x=y$ and $y\calcSame z$.
    Then $x\calcSame z$.
\end{lemma}
\begin{proof}
    \begin{align*}
        x &\calcSame y \explanation{by \obv{calc_same}} \\
          &\calcSame z
    \end{align*}
\end{proof}
"#,
    )
    .unwrap_err();
    assert!(
        matches!(error, CheckingError::ProofStepMismatch(ref msg)
        if msg.contains("side condition")),
        "{error:?}"
    );
}
