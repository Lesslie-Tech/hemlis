//! `no-unreachable-definitions` and `no-unused-modules`: what no entry point reaches.
//!
//! Every reference is attributed to the top-level definition whose span contains it, giving
//! definition -> name edges. References outside any definition (instance bodies, derive heads,
//! class member implementations) are roots, as are the configured roots, everything the BEAM
//! graph or the Elixir scan names, and every definition of a library module or of a module
//! without an export list. Liveness is the closure over the edges, following operator aliases to
//! their targets. Unlike `no-unused-exports`, a definition kept alive only by dead code is dead.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::hash::{BuildHasherDefault, Hasher};

use rayon::iter::{IntoParallelRefIterator, ParallelIterator};

use super::unused_exports::{reportable_kind, Context};
use super::{Edit, Finding};
use crate::project::ProjectData;
use crate::{ast, nr};

pub const UNREACHABLE: &str = "no-unreachable-definitions";
pub const UNUSED_MODULES: &str = "no-unused-modules";

/// Multiplicative hasher (as in rustc's FxHash): far cheaper than SipHash for the small keys here,
/// and nothing in this analysis needs DoS resistance.
#[derive(Default)]
pub struct FxHasher(u64);

impl Hasher for FxHasher {
    fn write(&mut self, bytes: &[u8]) {
        for b in bytes {
            self.write_u64(*b as u64);
        }
    }
    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
    fn write_u32(&mut self, n: u32) {
        self.write_u64(n as u64);
    }
    fn write_usize(&mut self, n: usize) {
        self.write_u64(n as u64);
    }
    fn write_u8(&mut self, n: u8) {
        self.write_u64(n as u64);
    }
    fn finish(&self) -> u64 {
        self.0
    }
}

type HashMap<K, V> = std::collections::HashMap<K, V, BuildHasherDefault<FxHasher>>;
type HashSet<K> = std::collections::HashSet<K, BuildHasherDefault<FxHasher>>;

pub struct Liveness {
    pub live: HashSet<nr::Name>,
}

struct Index {
    /// Top-level definition spans, sorted by start.
    spans: Vec<(ast::Pos, ast::Pos, nr::Name)>,
    /// `max_hi[i]` is the greatest end among `spans[..=i]`; non-decreasing, so it can be searched.
    max_hi: Vec<ast::Pos>,
    /// The export list's extent, whose references are not uses.
    header: Option<(ast::Pos, ast::Pos)>,
}

impl Index {
    /// The first span, in sorted order, that contains `lo..hi`.
    fn enclosing(&self, lo: ast::Pos, hi: ast::Pos) -> Option<nr::Name> {
        // Only spans starting at or before `lo` can contain it, and of those the first one
        // ending at or after `hi` is the first whose running maximum end reaches `hi`.
        let starting_before = self.spans.partition_point(|(slo, _, _)| *slo <= lo);
        let first = self.max_hi.partition_point(|max| *max < hi);
        (first < starting_before).then(|| self.spans[first].2)
    }
}

pub fn compute(project: &ProjectData, ctx: &Context) -> Liveness {
    let mut index: BTreeMap<ast::Fi, Index> = BTreeMap::new();
    for m in project.modules.iter() {
        let mut spans = Vec::new();
        if let Some(defines) = project.defines.get(&m.me) {
            for (name, d) in defines.iter() {
                if name.3 != nr::Visibility::Public || name.module() != m.me {
                    continue;
                }
                let all = std::iter::once(d.name).chain(d.sig).chain(d.body.iter().copied());
                for span in all {
                    if let ast::Span::Known(_, lo, hi) = span {
                        spans.push((lo, hi, *name));
                    }
                }
            }
        }
        spans.sort();
        let header = m.module.0.as_ref().and_then(|h| match (h.5, h.6) {
            (ast::Span::Known(_, lo, _), ast::Span::Known(_, _, hi)) => Some((lo, hi)),
            _ => None,
        });
        let mut max_hi = Vec::with_capacity(spans.len());
        for (_, hi, _) in spans.iter() {
            max_hi.push(max_hi.last().map_or(*hi, |prev: &ast::Pos| (*prev).max(*hi)));
        }
        index.insert(m.fi, Index { spans, max_hi, header });
    }

    let all_usages: Vec<(&nr::Name, &BTreeSet<(ast::Span, nr::Sort)>)> =
        project.usages.values().flatten().collect();
    let (mut edges, mut roots) = all_usages
        .par_iter()
        .fold(
            || (HashMap::<nr::Name, Vec<nr::Name>>::default(), HashSet::<nr::Name>::default()),
            |(mut edges, mut roots), (name, uses)| {
                for (span, sort) in uses.iter() {
                    if *sort != nr::Sort::Ref {
                        continue;
                    }
                    let Some(idx) = span.fi().and_then(|fi| index.get(&fi)) else { continue };
                    let (lo, hi) = (span.lo(), span.hi());
                    if idx.header.is_some_and(|(hlo, hhi)| hlo <= lo && hi <= hhi) {
                        continue;
                    }
                    match idx.enclosing(lo, hi) {
                        Some(definition) => edges.entry(definition).or_default().push(**name),
                        None => {
                            roots.insert(**name);
                        }
                    }
                }
                (edges, roots)
            },
        )
        .reduce(
            || (HashMap::default(), HashSet::default()),
            |(mut edges, mut roots), (more_edges, more_roots)| {
                for (definition, mut targets) in more_edges {
                    edges.entry(definition).or_default().append(&mut targets);
                }
                roots.extend(more_roots);
                (edges, roots)
            },
        );
    for targets in edges.values_mut() {
        let via_alias: Vec<nr::Name> = targets
            .iter()
            .filter_map(|t| project.operator_aliases.get(t).copied())
            .collect();
        targets.extend(via_alias);
    }
    for op in roots.clone() {
        if let Some(target) = project.operator_aliases.get(&op) {
            roots.insert(*target);
        }
    }

    for m in project.modules.iter() {
        let module_name = project.name(m.me);
        let whole_module = ctx.skip_module(module_name)
            || m.module.0.as_ref().is_some_and(|h| h.1.is_none());
        if let Some(defines) = project.defines.get(&m.me) {
            for name in defines.keys() {
                if name.3 != nr::Visibility::Public || name.module() != m.me {
                    continue;
                }
                if whole_module || ctx.is_root(module_name, project.name(name.name())) {
                    roots.insert(*name);
                }
            }
        }
    }

    let mut live = roots.clone();
    let mut queue: VecDeque<nr::Name> = roots.into_iter().collect();
    while let Some(name) = queue.pop_front() {
        if let Some(targets) = edges.get(&name) {
            for t in targets.iter() {
                if live.insert(*t) {
                    queue.push_back(*t);
                }
            }
        }
    }
    Liveness { live }
}

pub fn check_unreachable(project: &ProjectData, ctx: &Context, liveness: &Liveness) -> Vec<Finding> {
    let mut findings = Vec::new();
    for m in project.modules.iter() {
        let Some(header) = m.module.0.as_ref() else { continue };
        let module_name = project.name(m.me);
        if ctx.skip_module(module_name) || header.1.is_none() {
            continue;
        }
        let Some(defines) = project.defines.get(&m.me) else { continue };
        let exported: BTreeSet<nr::Name> = project
            .exports
            .get(&m.me)
            .map(|exports| {
                exports
                    .iter()
                    .map(|e| match e {
                        nr::Export::Just(n) => *n,
                        nr::Export::ConstructorsAll(t, _, _) | nr::Export::ConstructorsSome(t, _, _) => *t,
                    })
                    .collect()
            })
            .unwrap_or_default();
        for (name, d) in defines.iter() {
            if name.3 != nr::Visibility::Public || name.module() != m.me || liveness.live.contains(name) {
                continue;
            }
            // Nothing references it at all: `no-unused-definitions` already reports that.
            let referenced = project
                .usages
                .get(&m.me)
                .and_then(|u| u.get(name))
                .is_some_and(|uses| uses.iter().any(|(_, sort)| sort.is_ref()));
            if !referenced {
                continue;
            }
            let text = project.name(name.name());
            let Some(kind) = reportable_kind(ctx.opts, name.scope(), text) else { continue };
            let note = if exported.contains(name) { ", nor is anything that uses it" } else { "" };
            findings.push(Finding {
                rule: UNREACHABLE,
                span: d.name,
                message: format!("{} `{}` is not reachable from any entry point{}", capitalise(kind), text, note),
                fix: None,
            });
        }
    }
    findings
}

pub fn check_unused_modules(project: &ProjectData, ctx: &Context, liveness: &Liveness) -> Vec<Finding> {
    let mut findings = Vec::new();
    for m in project.modules.iter() {
        let Some(header) = m.module.0.as_ref() else { continue };
        let module_name = project.name(m.me);
        if ctx.skip_module(module_name) || header.1.is_none() {
            continue;
        }
        let Some(defines) = project.defines.get(&m.me) else { continue };
        let mut any = false;
        let mut any_live = false;
        for name in defines.keys() {
            let counts = matches!(name.scope(), nr::Scope::Term | nr::Scope::Type | nr::Scope::Class);
            if name.3 != nr::Visibility::Public || name.module() != m.me || !counts {
                continue;
            }
            any = true;
            if liveness.live.contains(name) {
                any_live = true;
                break;
            }
        }
        if any && !any_live {
            // Safe only when nothing else imports the module: an empty-looking import (brought
            // in solely for its instances) would otherwise lose its source file.
            let fix = (!project.modules.iter().any(|other| other.me != m.me && other.deps.contains(&m.me)))
                .then(|| vec![Edit::DeleteFile(m.fi)]);
            findings.push(Finding {
                rule: UNUSED_MODULES,
                span: header.0 .0 .1,
                message: format!("Module `{}` has no definition reachable from any entry point", module_name),
                fix,
            });
        }
    }
    findings
}

fn capitalise(s: &str) -> String {
    let mut chars = s.chars();
    match chars.next() {
        Some(first) => first.to_uppercase().collect::<String>() + chars.as_str(),
        None => String::new(),
    }
}
