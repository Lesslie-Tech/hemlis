//! Whole-project loading and name resolution, shared by every CLI driver that
//! needs more than one file: `-r`, `-W` and `--review`.

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::{fs, io};

use dashmap::DashMap;
use rayon::iter::{
    IndexedParallelIterator, IntoParallelIterator, IntoParallelRefIterator, ParallelIterator,
};

use crate::{ast, build_builtins, lexer, nr, parser};

/// Imports of one module: alias (or `None` for unqualified) -> source module -> what it brings in.
pub type Imports = BTreeMap<Option<ast::Ud>, BTreeMap<ast::Ud, nr::Imported>>;

/// One successfully read and parsed module.
pub struct ParsedModule {
    /// The path exactly as given on the command line.
    pub path: String,
    pub fi: ast::Fi,
    pub src: String,
    pub module: ast::Module,
    pub me: ast::Ud,
    /// The modules this module imports.
    pub deps: BTreeSet<ast::Ud>,
}

/// Everything name resolution knows about a set of files, folded up per module.
pub struct ProjectData {
    /// Parsed modules in command-line order. Files that failed to read or parse are absent.
    pub modules: Vec<ParsedModule>,
    /// Interned name -> text.
    pub names: BTreeMap<ast::Ud, String>,
    pub prim: ast::Ud,
    /// Exports per module, including the compiler builtins.
    pub exports: BTreeMap<ast::Ud, nr::ExportList>,
    pub imports: BTreeMap<ast::Ud, Imports>,
    /// Per module: every name the module mentions, plus every reference from other modules to
    /// names defined in it.
    pub usages: BTreeMap<ast::Ud, BTreeMap<nr::Name, BTreeSet<(ast::Span, nr::Sort)>>>,
    pub resolved: BTreeMap<ast::Ud, BTreeMap<(ast::Pos, ast::Pos), nr::Name>>,
    /// Top-level definitions per module, with name, signature and body spans.
    pub defines: BTreeMap<ast::Ud, BTreeMap<nr::Name, nr::DefineSpans>>,
    /// Operator -> the name it aliases, across all modules.
    pub operator_aliases: BTreeMap<nr::Name, nr::Name>,
    /// Every name declared as a member of a `class`, across all modules.
    pub class_members: BTreeSet<nr::Name>,
    /// Resolver errors and warnings, in resolution order.
    pub errors: Vec<nr::NRerrors>,
    /// Modules that never resolved because a dependency never became available, with the
    /// missing dependencies. Command-line order.
    pub deadlocked: Vec<(ast::Ud, Vec<ast::Ud>)>,
    /// Files that could not be read, command-line order.
    pub read_errors: Vec<(String, io::Error)>,
}

impl ProjectData {
    pub fn name(&self, ud: ast::Ud) -> &str {
        self.names.get(&ud).map(String::as_str).unwrap_or("?")
    }

    pub fn path_of(&self, fi: ast::Fi) -> Option<&str> {
        self.modules.iter().find(|m| m.fi == fi).map(|m| m.path.as_str())
    }
}

enum ParseOutcome {
    Ok(Box<ParsedModule>),
    ReadError(io::Error),
    Skipped,
}

/// What a module's name resolution produced, apart from its exports.
#[derive(Default)]
struct Resolved {
    errors: Vec<nr::NRerrors>,
    imports: BTreeMap<Option<ast::Ud>, BTreeMap<ast::Ud, nr::Imported>>,
    references: BTreeMap<nr::Name, BTreeSet<(ast::Span, nr::Sort)>>,
    global_usages: BTreeMap<nr::Name, BTreeSet<(ast::Span, nr::Sort)>>,
    resolved: BTreeMap<(ast::Pos, ast::Pos), nr::Name>,
    defines: BTreeMap<nr::Name, nr::DefineSpans>,
    operator_aliases: BTreeMap<nr::Name, nr::Name>,
    class_members: BTreeSet<nr::Name>,
}

/// A module's exports (until published) and everything else its resolution produced.
type ModuleResult = (Vec<nr::Export>, Resolved);

/// Shared state of the dependency-driven resolution in `resolve_project`.
struct Sched<'a> {
    modules: &'a [ParsedModule],
    prim: ast::Ud,
    exports: &'a DashMap<ast::Ud, nr::ExportList>,
    results: Vec<Mutex<Option<ModuleResult>>>,
    /// Modules with this name that have yet to finish.
    left: HashMap<ast::Ud, AtomicUsize>,
    by_me: HashMap<ast::Ud, Vec<usize>>,
    /// Modules that import this name, and for each module the imports not yet published.
    dependents: HashMap<ast::Ud, Vec<usize>>,
    waiting: Vec<AtomicUsize>,
    /// Keep everything a module produced, or only its errors.
    keep_all: bool,
}

impl<'a> Sched<'a> {
    fn run(&'a self, s: &rayon::Scope<'a>, i: usize) {
        let m = &self.modules[i];
        let mut n = nr::N::new(m.me, self.exports);
        nr::resolve_names(&mut n, self.prim, &m.module);
        // Whatever is not kept (at least the scopes and import tables) is dropped here, on the
        // worker, instead of one module at a time on the thread that merges.
        let result = if self.keep_all {
            (
                n.exports,
                Resolved {
                    errors: n.errors,
                    imports: n.imports,
                    references: n.references,
                    global_usages: n.global_usages,
                    resolved: n.resolved,
                    defines: n.defines,
                    operator_aliases: n.operator_aliases,
                    class_members: n.class_members,
                },
            )
        } else {
            (n.exports, Resolved { errors: n.errors, ..Default::default() })
        };
        *self.results[i].lock().unwrap() = Some(result);
        if self.left[&m.me].fetch_sub(1, Ordering::AcqRel) != 1 {
            return;
        }
        for &j in &self.by_me[&m.me] {
            let mut slot = self.results[j].lock().unwrap();
            let (module_exports, _) = slot.as_mut().unwrap();
            self.exports.insert(m.me, std::sync::Arc::new(std::mem::take(module_exports)));
        }
        for &j in self.dependents.get(&m.me).into_iter().flatten() {
            if self.waiting[j].fetch_sub(1, Ordering::AcqRel) == 1 {
                s.spawn(move |s| self.run(s, j));
            }
        }
    }
}

/// Reads, parses and resolves `files` as one project. A module resolves as soon as the modules it
/// imports are done, in parallel with everything else that is ready. What the modules produce is
/// merged afterwards in dependency-wave order (command-line order within a wave), so the folded
/// maps are identical to resolving wave by wave.
pub fn resolve_project(files: &[String]) -> ProjectData {
    resolve(files, true)
}

/// Like `resolve_project`, but keeps only what the warnings need: `modules`, `names`, `errors`,
/// `deadlocked` and `read_errors`. The per-module maps (`imports`, `usages`, `resolved`,
/// `defines`, ...) hold an empty entry per module, which makes this noticeably cheaper.
pub fn resolve_project_errors_only(files: &[String]) -> ProjectData {
    resolve(files, false)
}

fn resolve(files: &[String], keep_all: bool) -> ProjectData {
    let (exports, prim, names) = build_builtins();

    let outcomes: Vec<ParseOutcome> = files
        .par_iter()
        .enumerate()
        .map(|(i, path)| match fs::read_to_string(path) {
            Err(e) => ParseOutcome::ReadError(e),
            Ok(src) => {
                let fi = ast::Fi(i);
                let (l, _comments) = lexer::lex(&src, fi);
                let mut p = parser::P::new(&l, &names);
                let parsed = parser::module(&mut p).and_then(|module| {
                    let header = module.0.clone()?;
                    let me = header.0 .0 .0;
                    let deps = header.2.iter().map(|x| x.from.0 .0).collect();
                    Some(Box::new(ParsedModule { path: path.clone(), fi, src, module, me, deps }))
                });
                parsed.map_or(ParseOutcome::Skipped, ParseOutcome::Ok)
            }
        })
        .collect();

    let mut modules = Vec::new();
    let mut read_errors = Vec::new();
    for (path, outcome) in files.iter().zip(outcomes) {
        match outcome {
            ParseOutcome::Ok(m) => modules.push(*m),
            ParseOutcome::ReadError(e) => read_errors.push((path.clone(), e)),
            ParseOutcome::Skipped => {}
        }
    }

    // Waves fix the order the results are merged in (and so the order of `errors`). Computing
    // them takes only the import graph, so it is cheap and needs no resolution.
    let mut done: BTreeSet<_> = exports.iter().map(|k| *k.key()).collect();
    let initial_done = done.clone();
    let mut order: Vec<usize> = Vec::new();
    let mut remaining: Vec<usize> = (0..modules.len()).collect();
    loop {
        let (todo, rest): (Vec<_>, Vec<_>) = remaining
            .into_iter()
            .partition(|&i| !done.contains(&modules[i].me) && modules[i].deps.is_subset(&done));
        remaining = rest;
        if todo.is_empty() {
            break;
        }
        done.extend(todo.iter().map(|&i| modules[i].me));
        order.extend(todo);
    }

    // A module may resolve once every module it imports has published its exports; those exports
    // are the only thing resolution reads from other modules. The last module of a name publishes
    // for all of them in order, so a repeated module name still resolves to the last one.
    let mut by_me: HashMap<ast::Ud, Vec<usize>> = HashMap::new();
    let mut dependents: HashMap<ast::Ud, Vec<usize>> = HashMap::new();
    let mut waiting: Vec<AtomicUsize> = (0..modules.len()).map(|_| AtomicUsize::new(0)).collect();
    for &i in &order {
        by_me.entry(modules[i].me).or_default().push(i);
        for d in modules[i].deps.iter().filter(|d| !initial_done.contains(d)) {
            dependents.entry(*d).or_default().push(i);
            *waiting[i].get_mut() += 1;
        }
    }
    let sched = Sched {
        modules: &modules,
        prim,
        exports: &exports,
        results: modules.iter().map(|_| Mutex::new(None)).collect(),
        left: by_me.iter().map(|(me, v)| (*me, AtomicUsize::new(v.len()))).collect(),
        by_me,
        dependents,
        waiting,
        keep_all,
    };
    let sched_ref = &sched;
    rayon::scope(|s| {
        for &i in &order {
            if sched_ref.waiting[i].load(Ordering::Relaxed) == 0 {
                s.spawn(move |s| sched_ref.run(s, i));
            }
        }
    });
    let pending: Vec<(ast::Ud, Resolved)> = order
        .iter()
        .map(|&i| (modules[i].me, sched.results[i].lock().unwrap().take().unwrap().1))
        .collect();
    drop(sched);
    let remaining: Vec<&ParsedModule> = remaining.into_iter().map(|i| &modules[i]).collect();

    let mut imports = BTreeMap::new();
    let mut resolved = BTreeMap::new();
    let mut defines = BTreeMap::new();
    let mut operator_aliases = BTreeMap::new();
    let mut class_members = BTreeSet::new();
    let mut errors = Vec::new();
    // Per definer: its own references, plus every other module's use of its names. A module's own
    // references can be taken as the base because only modules resolved after it use its names.
    type Sites = BTreeMap<nr::Name, BTreeSet<(ast::Span, nr::Sort)>>;
    type Uses = Vec<(nr::Name, BTreeSet<(ast::Span, nr::Sort)>)>;
    let mut targets: BTreeMap<ast::Ud, (Sites, Uses)> = BTreeMap::new();
    let mut globals = Vec::with_capacity(pending.len());
    for (me, mut r) in pending {
        errors.append(&mut r.errors);
        imports.insert(me, r.imports);
        resolved.insert(me, r.resolved);
        defines.insert(me, r.defines);
        operator_aliases.append(&mut r.operator_aliases);
        class_members.append(&mut r.class_members);
        targets.insert(me, (r.references, Vec::new()));
        globals.push(r.global_usages);
    }
    for g in globals {
        for (name, sites) in g {
            targets.entry(name.module()).or_default().1.push((name, sites));
        }
    }
    let built: Vec<(ast::Ud, Sites)> = targets
        .into_par_iter()
        .map(|(definer, (mut base, uses))| {
            for (name, sites) in uses {
                match base.entry(name) {
                    Entry::Vacant(v) => {
                        v.insert(sites);
                    }
                    Entry::Occupied(mut o) => o.get_mut().extend(sites),
                }
            }
            (definer, base)
        })
        .collect();
    let usages: BTreeMap<ast::Ud, Sites> = built.into_iter().collect();

    let deadlocked = remaining
        .iter()
        .map(|m| (m.me, m.deps.difference(&done).copied().collect::<Vec<_>>()))
        .filter(|(_, missing)| !missing.is_empty())
        .collect();

    ProjectData {
        modules,
        names: names.iter().map(|k| (*k.key(), k.value().clone())).collect(),
        prim,
        exports: exports.into_iter().collect(),
        imports,
        usages,
        resolved,
        defines,
        operator_aliases,
        class_members,
        errors,
        deadlocked,
        read_errors,
    }
}
