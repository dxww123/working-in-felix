//! Recover list layout from scanned tokens without changing the checked syntax.
//! Only actual conjunctions can become lists. Text in comments, titles and
//! record field lists cannot create an extra assertion.
use super::*;
use felix_syntax::{Located, Location};

pub(super) struct List {
    ordered: bool,
    items: Vec<Location>,
    end: Location,
}

pub(super) fn scan(tokens: &[Located<Token>]) -> Vec<List> {
    let mut lists = Vec::new();
    let mut stack = Vec::new();
    for token in tokens {
        match &token.value {
            Token::BeginEnv(env) if matches!(env.as_str(), "itemize" | "enumerate") => {
                stack.push((env == "enumerate", Vec::new()));
            }
            Token::Command(cmd) if cmd == "item" => {
                if let Some((_, items)) = stack.last_mut() {
                    items.push(token.location.clone());
                }
            }
            Token::EndEnv(env) if matches!(env.as_str(), "itemize" | "enumerate") => {
                if let Some((ordered, items)) = stack.pop() {
                    if items.len() >= 2 {
                        lists.push(List {
                            ordered,
                            items,
                            end: token.location.clone(),
                        });
                    }
                }
            }
            _ => {}
        }
    }
    lists
}

// The parser folds the items to the left. Check every separator, so an
// ordinary "and" within an item stays in that item, even on the same line.
impl List {
    fn parts<'s>(&self, mut stmt: &'s Stmt) -> Option<Vec<&'s Stmt>> {
        let mut parts = Vec::new();
        for item in self.items[1..].iter().rev() {
            match stmt {
                Stmt::Connected {
                    connective: Connective::Conjunction,
                    location: Some(loc),
                    left,
                    right,
                } if loc == item => {
                    parts.push(right.as_ref());
                    stmt = left;
                }
                _ => return None,
            }
        }
        parts.push(stmt);
        parts.reverse();
        Some(parts)
    }
}

impl LowerCtx<'_> {
    pub(super) fn lower_list(&mut self, stmt: &Stmt) -> Option<DocNode> {
        let loc = stmt.location()?;
        let list = self.lists.iter().find(|l| l.items.last() == Some(loc))?;
        let parts = list.parts(stmt)?;
        // Keep a complete, grouped "and" fallback in the v2 children for
        // consumers which do not interpret the optional list annotation.
        let mut children = Vec::new();
        for part in parts {
            if !children.is_empty() {
                children.push(DocNode::Txt(" ".into()));
                children.push(kw("and", "builtin#and"));
                children.push(DocNode::Txt(" ".into()));
            }
            children.push(DocNode::Grp(self.lower_stmt_operand(part)));
        }
        Some(DocNode::ConjunctionList {
            ordered: list.ordered,
            children,
        })
    }
}

// Suppose and Assume are split into individual hypotheses by the parser.
// Rejoin only consecutive checked conjuncts covered by the same list, with
// at least one per item. Any unmatched layout leaves those hypotheses alone.
pub(super) fn rejoin<'s>(
    lists: &[List],
    stmts: impl Iterator<Item = &'s Stmt>,
) -> Option<(Stmt, usize)> {
    if lists.is_empty() {
        return None;
    }
    let mut stmts = stmts.peekable();
    let first = stmts.peek()?.location()?;
    // Inner lists close first, so the last enclosing list is the outer one.
    let list = lists
        .iter()
        .rev()
        .find(|l| &l.items[0] < first && first < &l.end)?;
    let parts: Vec<_> = stmts
        .take_while(|s| s.location().is_some_and(|p| p < &list.end))
        .collect();
    if parts.len() < list.items.len() {
        return None;
    }
    Some((list.join(lists, &parts, MAX_DOC_NESTING)?, parts.len()))
}

fn append(left: Option<Stmt>, right: Stmt, separator: Option<Location>) -> Stmt {
    match left {
        None => right,
        Some(left) => Stmt::Connected {
            connective: Connective::Conjunction,
            location: separator,
            left: Box::new(left),
            right: Box::new(right),
        },
    }
}

impl List {
    fn join(&self, lists: &[List], mut parts: &[&Stmt], depth: usize) -> Option<Stmt> {
        let remaining = depth.checked_sub(1)?;
        let mut result = None;
        for (i, start) in self.items.iter().enumerate() {
            let end = self.items.get(i + 1).unwrap_or(&self.end);
            let mut item = None;
            while let Some(first) = parts.first() {
                let loc = first.location()?;
                if loc >= end {
                    break;
                }
                if loc <= start {
                    return None;
                }
                let nested = lists.iter().rev().find(|l| {
                    start < &l.items[0] && &l.items[0] < loc && loc < &l.end && &l.end < end
                });
                let (piece, n) = if let Some(inner) = nested {
                    let n = parts.partition_point(|s| s.location().is_some_and(|p| p < &inner.end));
                    (inner.join(lists, &parts[..n], remaining)?, n)
                } else {
                    ((*first).clone(), 1)
                };
                item = Some(append(item, piece, None));
                parts = &parts[n..];
            }
            result = Some(append(result, item?, Some(start.clone())));
        }
        result
    }
}
