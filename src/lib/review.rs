//! `hemlis --review`: the review tool. Every finding carries a rule name, a JSON config turns
//! rules on and off, a per-file baseline keeps pre-existing findings from failing the run, and
//! output is text or JSON.

pub mod beam;
pub mod config;
pub mod reachability;
pub mod roots;
pub mod suppress;
pub mod unused_exports;

use std::collections::{BTreeMap, BTreeSet};
use std::io::IsTerminal;
use std::path::PathBuf;
use std::{env, fs, io};

use rayon::iter::{IntoParallelRefIterator, ParallelIterator};
use serde::Serialize;

use crate::project::{self, ProjectData};
use crate::style::rule_names as style_rules;
use crate::{ast, nr, source, style};

pub const EXIT_OK: i32 = 0;
pub const EXIT_FINDINGS: i32 = 1;
pub const EXIT_ERROR: i32 = 2;

pub const NO_UNUSED_IMPORTS: &str = "no-unused-imports";
pub const NO_UNUSED_LOCALS: &str = "no-unused-locals";
pub const NO_UNUSED_DEFINITIONS: &str = "no-unused-definitions";
pub const NO_UNUSED_CONSTRUCTORS: &str = "no-unused-constructors";

/// `--fix` re-runs until a pass changes nothing, since one fix uncovers the next (dropping an
/// export makes the definition unused, deleting it makes its imports unused).
const MAX_FIX_PASSES: usize = 10;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RuleKind {
    /// Looks at one module at a time.
    Module,
    /// Needs the whole project resolved before it can conclude anything.
    Project,
}

pub struct RuleInfo {
    pub name: &'static str,
    pub kind: RuleKind,
    pub description: &'static str,
}

pub const RULES: &[RuleInfo] = &[
    RuleInfo {
        name: style_rules::FORBIDDEN_OPERATOR,
        kind: RuleKind::Module,
        description: "Operators that read backwards, e.g. `=<<` and `<<<`",
    },
    RuleInfo {
        name: style_rules::CONFUSING_MAP_OPERATOR,
        kind: RuleKind::Module,
        description: "Nested-map operators such as `<$$>` and `<##>`",
    },
    RuleInfo {
        name: style_rules::OPERATOR_SWAP,
        kind: RuleKind::Module,
        description: "Comparisons written with the constant on the left",
    },
    RuleInfo {
        name: style_rules::OP_TO_PARENS,
        kind: RuleKind::Module,
        description: "`f $ x` that should be `f (x)`",
    },
    RuleInfo {
        name: style_rules::UNNECESSARY_PARENS,
        kind: RuleKind::Module,
        description: "Parentheses around an expression that does not need them",
    },
    RuleInfo {
        name: style_rules::UNNECESSARY_TYPE_PARENS,
        kind: RuleKind::Module,
        description: "Parentheses around a type that does not need them",
    },
    RuleInfo {
        name: style_rules::UNNECESSARY_BINDER_PARENS,
        kind: RuleKind::Module,
        description: "Parentheses around a pattern that do not need them",
    },
    RuleInfo {
        name: style_rules::IF_TO_CASE,
        kind: RuleKind::Module,
        description: "Multi-line `if` that should be a `case`",
    },
    RuleInfo {
        name: style_rules::UNQUALIFIED_DO,
        kind: RuleKind::Module,
        description: "`do`/`ado` without a monad qualifier",
    },
    RuleInfo {
        name: style_rules::DO_LEADING_LET,
        kind: RuleKind::Module,
        description: "`do` block that starts with a `let` (fix: move it before the `do`)",
    },
    RuleInfo {
        name: style_rules::UNQUALIFIED_PURE,
        kind: RuleKind::Module,
        description: "Bare `pure`",
    },
    RuleInfo {
        name: style_rules::QUALIFIED_CONSTRUCTOR,
        kind: RuleKind::Module,
        description: "Qualified `Just`/`Nothing`/`Left`/`Right`",
    },
    RuleInfo {
        name: style_rules::MAYBE_EITHER_PURE,
        kind: RuleKind::Module,
        description: "`Maybe.pure`/`Either.pure` that should be `Just`/`Right`",
    },
    RuleInfo {
        name: style_rules::IMPORT_EXACT_NAME,
        kind: RuleKind::Module,
        description: "Import alias that is not the module's canonical name",
    },
    RuleInfo {
        name: style_rules::IMPORT_CTX_NAMING,
        kind: RuleKind::Module,
        description: "`Ctx.*` modules imported under a non-standard alias",
    },
    RuleInfo {
        name: style_rules::PREFER_LET,
        kind: RuleKind::Module,
        description: "`where` that should be `let`",
    },
    RuleInfo {
        name: style_rules::DOCSTRING_FORMAT,
        kind: RuleKind::Module,
        description: "Doc comments not written as `-- | `",
    },
    RuleInfo {
        name: style_rules::NO_MODULE_REEXPORT,
        kind: RuleKind::Module,
        description: "`module X` re-exports outside the designated barrel modules",
    },
    RuleInfo {
        name: style_rules::MISSING_EXPORT_LIST,
        kind: RuleKind::Module,
        description: "Module header without an export list",
    },
    RuleInfo {
        name: style_rules::PARTIAL_CONSTRUCTORS,
        kind: RuleKind::Module,
        description: "Partial constructor lists `T(A, B)` in imports/exports (use `T(..)` or `T`)",
    },
    RuleInfo {
        name: style_rules::CASE_AS_LET,
        kind: RuleKind::Module,
        description: "Single-branch `case` that should be a `let`",
    },
    RuleInfo {
        name: style_rules::CASE_AS_LAMBDA,
        kind: RuleKind::Module,
        description: "Single-branch `case _ of` that should be a lambda",
    },
    RuleInfo {
        name: NO_UNUSED_IMPORTS,
        kind: RuleKind::Module,
        description: "Imports, import aliases and imported constructors that are never used (fix: delete)",
    },
    RuleInfo {
        name: NO_UNUSED_LOCALS,
        kind: RuleKind::Module,
        description: "Local bindings that are never used",
    },
    RuleInfo {
        name: NO_UNUSED_DEFINITIONS,
        kind: RuleKind::Module,
        description: "Unexported top-level definitions nothing in the module uses (fix: delete)",
    },
    RuleInfo {
        name: NO_UNUSED_CONSTRUCTORS,
        kind: RuleKind::Module,
        description: "Data constructors of an unused type",
    },
    RuleInfo {
        name: unused_exports::NAME,
        kind: RuleKind::Project,
        description: "Exports no other module references (fix: stop exporting)",
    },
    RuleInfo {
        name: reachability::UNREACHABLE,
        kind: RuleKind::Project,
        description: "Definitions no entry point reaches, even through other dead code",
    },
    RuleInfo {
        name: reachability::UNUSED_MODULES,
        kind: RuleKind::Project,
        description: "Modules none of whose definitions any entry point reaches (fix: delete the file, when unimported)",
    },
];

pub fn find_rule(name: &str) -> Option<&'static RuleInfo> {
    RULES.iter().find(|r| r.name == name)
}

#[derive(Debug, Default)]
pub struct ReviewOptions {
    /// Explicit config path; otherwise `hemlis-review.json` in the current directory if present.
    pub config: Option<String>,
    /// Only run these rules (all enabled rules when empty).
    pub rules: Vec<String>,
    pub module_rules_only: bool,
    pub json: bool,
    pub update_baseline: bool,
    /// Report everything, ignoring `review/suppressed/`.
    pub no_baseline: bool,
    /// Apply the fixes of reported findings, re-run until nothing changes, and report only what
    /// could not be fixed.
    pub fix: bool,
    pub list_rules: bool,
    /// Path to an xref edge file; overrides the rule's `beam-edges` option.
    pub beam_edges: Option<String>,
}

/// A source edit.
#[derive(Debug, Clone)]
pub enum Edit {
    /// Replace the span with the text (empty text deletes).
    Replace(ast::Span, String),
    /// Delete whole lines, inclusive, plus the `--` comment lines directly above and one of the
    /// blank lines left around the hole.
    DeleteLines { fi: ast::Fi, from: usize, to: usize },
    /// Delete the whole file: the fix for `no-unused-modules`, when nothing imports it. Any other
    /// edit queued for the same file in the same pass is dropped in its favour.
    DeleteFile(ast::Fi),
}

pub struct Finding {
    pub rule: &'static str,
    pub span: ast::Span,
    pub message: String,
    /// Edits that resolve the finding, when the rule has a safe one.
    pub fix: Option<Vec<Edit>>,
}

/// A finding with the file it belongs to: `path` as given on the command line, `rel` relative to
/// the config directory (stable across machines, used by the baseline and JSON output).
pub struct Located {
    pub path: String,
    pub rel: String,
    pub finding: Finding,
}

#[derive(Serialize)]
struct JsonFinding<'a> {
    rule: &'a str,
    path: &'a str,
    line: usize,
    col: usize,
    end_line: usize,
    end_col: usize,
    message: &'a str,
    fixable: bool,
}

#[derive(Serialize)]
struct JsonReport<'a> {
    findings: Vec<JsonFinding<'a>>,
    suppressed: usize,
    stale_baseline_entries: usize,
    fixed: usize,
}

fn nr_rule(e: &nr::NRerrors) -> Option<&'static str> {
    use nr::NRerrors::*;
    Some(match e {
        UnusedImport(..)
        | UnusedImportQualified(..)
        | UnusedImportUnqualified(..)
        | UnusedImportedConstructor(..)
        | UnusedImportTypeAndConstructor(..)
        | UnusedImportedConstructorsAll(..)
        | ImportDoesNothing(..) => NO_UNUSED_IMPORTS,
        UnusedDefinition(name, _) if name.scope() == nr::Scope::Namespace => NO_UNUSED_IMPORTS,
        // The resolver reports an unused `let` binding both as a local and as a definition;
        // `no-unused-locals` owns it.
        UnusedDefinition(name, _) if name.3 != nr::Visibility::Public => return None,
        UnusedLocal(..) => NO_UNUSED_LOCALS,
        UnusedDefinition(..) => NO_UNUSED_DEFINITIONS,
        UnusedConstructor(..) => NO_UNUSED_CONSTRUCTORS,
        _ => return None,
    })
}

/// The fix for an unused top-level definition: delete the whole declaration, signature included.
fn delete_definition(spans: &nr::DefineSpans) -> Option<Vec<Edit>> {
    let whole = spans.span();
    let fi = whole.fi()?;
    Some(vec![Edit::DeleteLines { fi, from: whole.lo().0, to: whole.hi().0 }])
}

fn import_entry_span(i: &ast::Import) -> ast::Span {
    match i {
        ast::Import::Value(s, _)
        | ast::Import::Symbol(s, _)
        | ast::Import::Typ(s, _)
        | ast::Import::TypDat(s, _, _)
        | ast::Import::TypSymbol(s, _)
        | ast::Import::Class(s, _) => *s,
    }
}

/// Every line an import declaration occupies.
fn import_decl_lines(decl: &ast::ImportDecl) -> (usize, usize) {
    let mut whole = decl.from.0 .1;
    for i in decl.names.iter().flatten() {
        whole = whole.merge(import_entry_span(i));
    }
    if let Some(to) = &decl.to {
        whole = whole.merge(to.0 .1);
    }
    (whole.lo().0, whole.hi().0)
}

/// Fixes for the resolver's unused-import findings: delete the declaration, drop one entry of
/// an explicit list, or drop a `(..)`. An import that also binds a qualified name is left alone
/// when the finding is about its list, since the alias may still be in use.
fn import_fix(project: &ProjectData, e: &nr::NRerrors) -> Option<Vec<Edit>> {
    use nr::NRerrors::*;
    let span = match e {
        UnusedImportQualified(_, s)
        | UnusedImportUnqualified(_, s)
        | ImportDoesNothing(_, s)
        | UnusedImport(_, _, s)
        | UnusedImportTypeAndConstructor(_, _, s) => *s,
        UnusedDefinition(name, spans) if name.scope() == nr::Scope::Namespace => spans.name,
        UnusedImportedConstructorsAll(_, _, region) => {
            return Some(vec![Edit::Replace(*region, String::new())]);
        }
        _ => return None,
    };
    let fi = span.fi()?;
    let m = project.modules.iter().find(|m| m.fi == fi)?;
    let decls = &m.module.0.as_ref()?.2;
    match e {
        // An unused alias: drop every `import X as Alias` declaration, unless one of them also
        // brings names in unqualified.
        UnusedDefinition(name, _) => {
            let aliased: Vec<&ast::ImportDecl> = decls
                .iter()
                .filter(|d| d.to.as_ref().is_some_and(|to| to.0 .0 == name.name()))
                .collect();
            if aliased.is_empty() || aliased.iter().any(|d| d.names.as_ref().is_some_and(|n| !n.is_empty())) {
                return None;
            }
            Some(
                aliased
                    .iter()
                    .map(|d| {
                        let (from, to) = import_decl_lines(d);
                        Edit::DeleteLines { fi, from, to }
                    })
                    .collect(),
            )
        }
        UnusedImportQualified(..) | UnusedImportUnqualified(..) | ImportDoesNothing(..) => {
            let decl = decls.iter().find(|d| span.contains(d.from.0 .1.lo()))?;
            if matches!(e, UnusedImportUnqualified(..)) && decl.to.is_some() {
                return None;
            }
            let (from, to) = import_decl_lines(decl);
            Some(vec![Edit::DeleteLines { fi, from, to }])
        }
        _ => {
            for decl in decls.iter() {
                let Some(names) = decl.names.as_ref() else { continue };
                let spans: Vec<ast::Span> = names.iter().map(import_entry_span).collect();
                let Some(i) = spans.iter().position(|s| *s == span) else { continue };
                if spans.len() == 1 {
                    if decl.to.is_some() {
                        return None;
                    }
                    let (from, to) = import_decl_lines(decl);
                    return Some(vec![Edit::DeleteLines { fi, from, to }]);
                }
                let (lo, hi) = match spans.get(i + 1) {
                    Some(next) => (span.lo(), next.lo()),
                    None => (spans[i - 1].hi(), span.hi()),
                };
                return Some(vec![Edit::Replace(ast::Span::known(fi, lo, hi), String::new())]);
            }
            None
        }
    }
}

/// Findings from the single-module rules: the resolver's unused-code warnings and the style rules.
/// Same two sources as `-W`, now tagged with a rule name.
pub fn module_findings(project: &ProjectData) -> Vec<Finding> {
    let mut out: Vec<Finding> = project
        .errors
        .iter()
        .filter_map(|e| {
            let rule = nr_rule(e)?;
            let (span, message) = crate::nrerror_as_warning(e, &project.names)?;
            let fix = match e {
                nr::NRerrors::UnusedDefinition(_, spans) if rule == NO_UNUSED_DEFINITIONS => {
                    delete_definition(spans)
                }
                _ if rule == NO_UNUSED_IMPORTS => import_fix(project, e),
                _ => None,
            };
            Some(Finding { rule, span, message, fix })
        })
        .collect();

    let style_findings: Vec<Finding> = project
        .modules
        .par_iter()
        .flat_map(|m| {
            style::check_module(&m.module, &m.src, m.fi)
                .into_iter()
                .filter_map(|sd| {
                    crate::style_warning_message(&sd.action).map(|message| Finding {
                        rule: sd.rule,
                        span: sd.cursor_span,
                        message: message.to_string(),
                        fix: None,
                    })
                })
                .collect::<Vec<_>>()
        })
        .collect();
    out.extend(style_findings);
    out
}

struct Setup {
    cfg: config::Config,
    cfg_dir: PathBuf,
    analysis_files: Vec<String>,
    report_only: Option<BTreeSet<PathBuf>>,
    want_exports: bool,
    want_reach: bool,
    export_opts: unused_exports::Options,
    reach_opts: unused_exports::Options,
}

impl Setup {
    fn selected(&self, opts: &ReviewOptions, rule: &str) -> bool {
        self.cfg.enabled(rule) && (opts.rules.is_empty() || opts.rules.iter().any(|r| r == rule))
    }

    fn edges_path(&self, opts: &ReviewOptions, options: &unused_exports::Options) -> Option<PathBuf> {
        opts.beam_edges
            .as_ref()
            .map(PathBuf::from)
            .or_else(|| options.beam_edges.as_ref().map(|p| self.cfg_dir.join(p)))
    }
}

/// Reads the config, validates the rule names and works out which files to analyse. Project
/// rules need the whole configured project even when the command line names a few files; those
/// files then only filter the report.
fn setup(opts: &ReviewOptions, files: &[String]) -> Result<Setup, String> {
    let (cfg, cfg_dir) = config::load(opts.config.as_deref())?;
    for rule in cfg.rules.keys().chain(opts.rules.iter()) {
        if find_rule(rule).is_none() {
            return Err(format!("unknown rule '{}' (see --list-rules)", rule));
        }
    }
    let selected = |rule: &str| {
        cfg.enabled(rule) && (opts.rules.is_empty() || opts.rules.iter().any(|r| r == rule))
    };
    let want_exports = !opts.module_rules_only && selected(unused_exports::NAME);
    let want_reach = !opts.module_rules_only
        && (selected(reachability::UNREACHABLE) || selected(reachability::UNUSED_MODULES));

    let report_only: Option<BTreeSet<PathBuf>> =
        (!files.is_empty()).then(|| files.iter().map(|f| canonical(f)).collect());
    if report_only.is_some() && opts.update_baseline {
        return Err("--update-baseline covers the whole project; do not pass files".into());
    }
    let analysis_files = if files.is_empty() || want_exports || want_reach {
        let mut configured = config::expand_files(&cfg, &cfg_dir)?;
        let known: BTreeSet<PathBuf> = configured.iter().map(|f| canonical(f)).collect();
        configured.extend(files.iter().filter(|f| !known.contains(&canonical(f))).cloned());
        configured
    } else {
        files.to_vec()
    };
    if analysis_files.is_empty() {
        return Err("no files to review".into());
    }

    // The reachability rules take their own options when given, else `no-unused-exports`'s.
    let options_of = |rule: &str| -> Result<Option<unused_exports::Options>, String> {
        match cfg.options(rule) {
            Some(map) => serde_json::from_value(serde_json::Value::Object(map.clone()))
                .map(Some)
                .map_err(|e| format!("invalid options for {}: {}", rule, e)),
            None => Ok(None),
        }
    };
    let export_opts = options_of(unused_exports::NAME)?.unwrap_or_default();
    let reach_opts = options_of(reachability::UNREACHABLE)?.unwrap_or_else(|| export_opts.clone());

    Ok(Setup { cfg, cfg_dir, analysis_files, report_only, want_exports, want_reach, export_opts, reach_opts })
}

struct Pass {
    located: Vec<Located>,
    applied: suppress::Applied,
    /// Indices into `located` that the baseline did not suppress.
    reported: Vec<usize>,
    read_errors: bool,
}

/// One analysis: resolve, run the rules, locate, sort and apply the baseline.
fn analyse(opts: &ReviewOptions, s: &Setup, baseline: &suppress::Baseline, warn: bool) -> Result<(ProjectData, Pass), String> {
    let project = project::resolve_project(&s.analysis_files);
    let mut read_errors = false;
    for (path, e) in project.read_errors.iter() {
        eprintln!("ERR: could not read '{}': {:?}", path, e);
        read_errors = true;
    }

    let mut findings = module_findings(&project);
    // The reachability rules share the exports rule's roots unless they were configured apart, in
    // which case loading them again would scan the same files for the same answer.
    let shared_ctx = s.want_exports && s.want_reach && s.reach_opts == s.export_opts;
    let mut loaded: Option<unused_exports::Context> = None;
    if s.want_exports {
        let ctx = unused_exports::Context::load(&s.export_opts, &s.cfg_dir, s.edges_path(opts, &s.export_opts).as_deref());
        if warn {
            for warning in ctx.warnings.iter() {
                eprintln!("WARN: {}", warning);
            }
        }
        findings.extend(unused_exports::check(&project, &ctx));
        loaded = Some(ctx);
    }
    if s.want_reach {
        let ctx = match loaded.take().filter(|_| shared_ctx) {
            Some(ctx) => ctx,
            None => {
                let ctx = unused_exports::Context::load(&s.reach_opts, &s.cfg_dir, s.edges_path(opts, &s.reach_opts).as_deref());
                if warn && !s.want_exports {
                    for warning in ctx.warnings.iter() {
                        eprintln!("WARN: {}", warning);
                    }
                }
                ctx
            }
        };
        let liveness = reachability::compute(&project, &ctx);
        if s.selected(opts, reachability::UNREACHABLE) {
            findings.extend(reachability::check_unreachable(&project, &ctx, &liveness));
        }
        if s.selected(opts, reachability::UNUSED_MODULES) {
            findings.extend(reachability::check_unused_modules(&project, &ctx, &liveness));
        }
    }
    findings.retain(|f| s.selected(opts, f.rule));
    if let Some(report_only) = &s.report_only {
        let reported_fis: BTreeSet<ast::Fi> = project
            .modules
            .iter()
            .filter(|m| report_only.contains(&canonical(&m.path)))
            .map(|m| m.fi)
            .collect();
        findings.retain(|f| f.span.fi().is_some_and(|fi| reported_fis.contains(&fi)));
    }

    let mut located: Vec<Located> = findings
        .into_iter()
        .filter_map(|finding| {
            let path = project.path_of(finding.span.fi()?)?;
            Some(Located {
                path: path.to_string(),
                rel: suppress::relative_path(path, &s.cfg_dir),
                finding,
            })
        })
        .collect();
    located.sort_by(|a, b| {
        (&a.rel, a.finding.span.lo(), a.finding.rule).cmp(&(&b.rel, b.finding.span.lo(), b.finding.rule))
    });

    let keys: Vec<(&str, &str)> = located.iter().map(|l| (l.finding.rule, l.rel.as_str())).collect();
    let applied = baseline.apply(&keys);
    let reported = applied.reported.iter().enumerate().filter_map(|(i, &r)| r.then_some(i)).collect();
    Ok((project, Pass { located, applied, reported, read_errors }))
}

/// Runs the review and returns the process exit code: 0 for no reported findings, 1 when
/// something was reported, 2 for a usage, config or read error.
pub fn run_cli(opts: ReviewOptions, files: Vec<String>) -> i32 {
    if opts.list_rules {
        for r in RULES {
            println!("{:<28} {:<8} {}", r.name, format!("{:?}", r.kind).to_lowercase(), r.description);
        }
        return EXIT_OK;
    }

    let mut s = match setup(&opts, &files) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("ERR: {}", e);
            return EXIT_ERROR;
        }
    };
    let baseline_dir = suppress::baseline_dir(&s.cfg_dir);
    let baseline = if opts.no_baseline || opts.update_baseline {
        suppress::Baseline::default()
    } else {
        match suppress::Baseline::load(&baseline_dir) {
            Ok(b) => b,
            Err(e) => {
                eprintln!("ERR: {}", e);
                return EXIT_ERROR;
            }
        }
    };

    let mut fixed = 0;
    let mut passes = 0;
    let (pass, failed) = loop {
        passes += 1;
        let (project, mut pass) = match analyse(&opts, &s, &baseline, passes == 1) {
            Ok(x) => x,
            Err(e) => {
                eprintln!("ERR: {}", e);
                return EXIT_ERROR;
            }
        };
        let failed = pass.read_errors;
        if !opts.fix {
            // About to report and exit: freeing the project's millions of map nodes only delays it.
            std::mem::forget(project);
            break (pass, failed);
        }
        let mut by_file: BTreeMap<&str, Vec<&Edit>> = BTreeMap::new();
        let mut unfixed = Vec::new();
        for &i in pass.reported.iter() {
            let l = &pass.located[i];
            match &l.finding.fix {
                Some(edits) => by_file.entry(l.path.as_str()).or_default().extend(edits.iter()),
                None => unfixed.push(i),
            }
        }
        let fixed_now = pass.reported.len() - unfixed.len();
        if fixed_now == 0 || passes >= MAX_FIX_PASSES {
            break (pass, failed);
        }
        match apply_fixes(&project, by_file) {
            Ok((files_written, deleted)) => {
                eprintln!("pass {}: applied {} fixes in {} files", passes, fixed_now, files_written);
                // Deleted files no longer exist to read; drop them so the next pass does not
                // treat them as a read error.
                s.analysis_files.retain(|f| !deleted.contains(f));
            }
            Err(e) => {
                eprintln!("ERR: {}", e);
                return EXIT_ERROR;
            }
        }
        fixed += fixed_now;
        pass.reported = unfixed;
    };

    let keys: Vec<(&str, &str)> = pass.located.iter().map(|l| (l.finding.rule, l.rel.as_str())).collect();
    if opts.update_baseline {
        return match suppress::write(&baseline_dir, &keys) {
            Ok(files_written) => {
                eprintln!("baseline updated: {} findings, {} rule files in {}", keys.len(), files_written, baseline_dir.display());
                if failed { EXIT_ERROR } else { EXIT_OK }
            }
            Err(e) => {
                eprintln!("ERR: {}", e);
                EXIT_ERROR
            }
        };
    }

    let reported: Vec<&Located> = pass.reported.iter().map(|&i| &pass.located[i]).collect();
    if opts.json {
        let report = JsonReport {
            findings: reported
                .iter()
                .map(|l| JsonFinding {
                    rule: l.finding.rule,
                    path: &l.rel,
                    line: l.finding.span.lo().0 + 1,
                    col: l.finding.span.lo().1 + 1,
                    end_line: l.finding.span.hi().0 + 1,
                    end_col: l.finding.span.hi().1 + 1,
                    message: &l.finding.message,
                    fixable: l.finding.fix.is_some(),
                })
                .collect(),
            suppressed: pass.applied.suppressed,
            stale_baseline_entries: pass.applied.stale,
            fixed,
        };
        println!("{}", serde_json::to_string_pretty(&report).expect("report is serialisable"));
    } else {
        // Same colouring rules as -W: only on a terminal, and never under NO_COLOR.
        let use_color = io::stdout().is_terminal() && env::var_os("NO_COLOR").is_none();
        let (bold, yellow, dim, reset) = if use_color {
            ("\x1b[1m", "\x1b[33m", "\x1b[2m", "\x1b[0m")
        } else {
            ("", "", "", "")
        };
        for l in reported.iter() {
            let (line, col) = l.finding.span.lo();
            println!(
                "{bold}{}:{}:{}:{reset} {dim}[{}]{reset} {yellow}{}{reset}",
                l.path,
                line + 1,
                col + 1,
                l.finding.rule,
                l.finding.message
            );
        }
        if fixed > 0 {
            eprintln!("applied {} fixes in {} passes", fixed, passes - 1);
        }
        if pass.applied.suppressed > 0 || pass.applied.stale > 0 {
            eprintln!(
                "{} findings reported, {} suppressed by the baseline{}",
                reported.len(),
                pass.applied.suppressed,
                if pass.applied.stale > 0 {
                    format!(" ({} baseline entries are stale, run --update-baseline)", pass.applied.stale)
                } else {
                    String::new()
                }
            );
        }
    }

    if failed {
        EXIT_ERROR
    } else if reported.is_empty() {
        EXIT_OK
    } else {
        EXIT_FINDINGS
    }
}

fn canonical(path: &str) -> PathBuf {
    fs::canonicalize(path).unwrap_or_else(|_| PathBuf::from(path))
}

/// `DeleteLines` as a byte range over `src`: the lines themselves, the `--` comment lines
/// directly above, and one of the blank lines around the hole so no double blank is left.
fn delete_lines_range(src: &str, from: usize, to: usize) -> Option<(usize, usize)> {
    let starts = source::line_starts(src);
    // `line_starts` ends with a start just past the final newline; that is not a line.
    let real_line = |l: usize| l < starts.len() && starts[l] < src.len();
    let blank = |l: usize| -> bool {
        let lo = starts[l];
        let hi = starts.get(l + 1).copied().unwrap_or(src.len());
        src[lo..hi].trim().is_empty()
    };
    let mut first = from;
    while first > 0 && src[starts[first - 1]..starts[first]].trim_start().starts_with("--") {
        first -= 1;
    }
    let mut end_line = to + 1;
    let blank_before = first > 0 && blank(first - 1);
    let blank_after = real_line(end_line) && blank(end_line);
    let at_eof = !real_line(end_line);
    if at_eof {
        if blank_before {
            first -= 1;
        }
    } else if blank_after && (blank_before || first == 0) {
        end_line += 1;
    }
    let lo = starts.get(first).copied()?;
    let hi = starts.get(end_line).copied().unwrap_or(src.len());
    Some((lo, hi))
}

/// Applies edits per file, last-to-first so earlier offsets stay valid. An edit overlapping one
/// already applied is skipped; the next pass picks it up. Returns the number of files touched and
/// the paths of any files deleted outright, so the caller can drop them from later passes.
fn apply_fixes(project: &ProjectData, by_file: BTreeMap<&str, Vec<&Edit>>) -> Result<(usize, Vec<String>), String> {
    let mut written = 0;
    let mut deleted = Vec::new();
    for (path, edits) in by_file {
        if edits.iter().any(|e| matches!(e, Edit::DeleteFile(_))) {
            fs::remove_file(path).map_err(|e| format!("could not delete '{}': {}", path, e))?;
            deleted.push(path.to_string());
            written += 1;
            continue;
        }
        let m = project
            .modules
            .iter()
            .find(|m| m.path == path)
            .ok_or_else(|| format!("no parsed source for '{}'", path))?;
        let mut ranges: Vec<(usize, usize, &str)> = edits
            .iter()
            .filter_map(|edit| match edit {
                Edit::Replace(span, text) => {
                    source::span_to_byte_range(&m.src, span).map(|(lo, hi)| (lo, hi, text.as_str()))
                }
                Edit::DeleteLines { from, to, .. } => delete_lines_range(&m.src, *from, *to).map(|(lo, hi)| (lo, hi, "")),
                Edit::DeleteFile(_) => None,
            })
            .collect();
        // An edit inside another edit's range is redundant (an unused entry of an import that
        // is deleted whole); keep the containing one.
        let all = ranges.clone();
        ranges.retain(|(lo, hi, _)| {
            !all.iter().any(|(lo2, hi2, _)| (lo2, hi2) != (lo, hi) && lo2 <= lo && hi <= hi2)
        });
        ranges.sort_by_key(|a| std::cmp::Reverse(a.0));
        ranges.dedup_by(|a, b| a.0 == b.0 && a.1 == b.1);
        let mut out = m.src.clone();
        let mut last_lo = usize::MAX;
        for (lo, hi, text) in ranges {
            if hi > last_lo {
                continue;
            }
            out.replace_range(lo..hi, text);
            last_lo = lo;
        }
        fs::write(path, out).map_err(|e| format!("could not write '{}': {}", path, e))?;
        written += 1;
    }
    Ok((written, deleted))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::Path;

    fn temp_project(name: &str) -> PathBuf {
        let dir = env::temp_dir().join(format!("hemlis-review-{}-{}", name, std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        fs::write(dir.join("hemlis-review.json"), r#"{ "files": ["*.purs"] }"#).unwrap();
        dir
    }

    fn fix_opts(dir: &Path, rules: &[&str]) -> ReviewOptions {
        ReviewOptions {
            config: Some(dir.join("hemlis-review.json").to_string_lossy().into_owned()),
            rules: rules.iter().map(|r| r.to_string()).collect(),
            fix: true,
            no_baseline: true,
            ..Default::default()
        }
    }

    #[test]
    fn fix_cascades_from_export_list_to_definition() {
        let dir = temp_project("cascade");
        fs::write(
            dir.join("A.purs"),
            "module A (foo, bar, baz) where\n\nfoo :: Int\nfoo = 1\n\n-- | Doc for bar.\nbar :: Int\nbar = 2\n\nbaz :: Int\nbaz = 3\n",
        )
        .unwrap();
        fs::write(dir.join("B.purs"), "module B (main) where\n\nimport A as A\n\nmain :: Int\nmain = A.foo\n").unwrap();

        let code = run_cli(fix_opts(&dir, &[unused_exports::NAME, NO_UNUSED_DEFINITIONS]), Vec::new());

        let a = fs::read_to_string(dir.join("A.purs")).unwrap();
        assert_eq!(a, "module A (foo) where\n\nfoo :: Int\nfoo = 1\n", "{}", a);
        // B's only export is `main`; a sole entry has no fix, so it is still reported.
        assert_eq!(code, EXIT_FINDINGS);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn fix_keeps_constructor_exports_next_to_a_removed_entry() {
        let dir = temp_project("typdat");
        fs::write(
            dir.join("A.purs"),
            "module A\n  ( foo\n  , Shape(..)\n  , bar\n  ) where\n\nfoo :: Int\nfoo = 1\n\ndata Shape = Circle | Square\n\nbar :: Int\nbar = 2\n",
        )
        .unwrap();
        fs::write(dir.join("B.purs"), "module B (main) where\n\nimport A as A\n\nmain :: A.Shape\nmain = A.Circle\n").unwrap();

        run_cli(fix_opts(&dir, &[unused_exports::NAME]), Vec::new());

        let a = fs::read_to_string(dir.join("A.purs")).unwrap();
        assert!(a.starts_with("module A\n  ( Shape(..)\n  ) where\n"), "{}", a);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn fix_trims_unused_imports() {
        let dir = temp_project("imports");
        fs::write(
            dir.join("A.purs"),
            "module A (foo, bar, Shape(..), baz) where\n\nfoo :: Int\nfoo = 1\n\nbar :: Int\nbar = 2\n\ndata Shape = Circle\n\nbaz :: Int\nbaz = 3\n",
        )
        .unwrap();
        fs::write(
            dir.join("B.purs"),
            "module B (main) where\n\nimport A (foo, bar, Shape(..), baz)\nimport A as A\nimport A (bar) as Only\n\nmain :: Int\nmain = foo + Only.bar\n",
        )
        .unwrap();
        fs::write(dir.join("C.purs"), "module C (c) where\n\nimport A as A\n\nc :: Int\nc = A.bar + A.baz\n").unwrap();

        run_cli(fix_opts(&dir, &[NO_UNUSED_IMPORTS]), Vec::new());

        let b = fs::read_to_string(dir.join("B.purs")).unwrap();
        // `bar` stays in the first list: the resolver tracks use per name, not per declaration.
        assert_eq!(b, "module B (main) where\n\nimport A (foo, bar)\nimport A (bar) as Only\n\nmain :: Int\nmain = foo + Only.bar\n");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn class_members_are_never_reported_as_unused_exports() {
        let dir = temp_project("class-members");
        fs::write(
            dir.join("A.purs"),
            "module A (class CellDisplay, render, defaultAlignment, unused) where\n\nclass CellDisplay v where\n  render :: v -> String\n  defaultAlignment :: v -> Int\n\nunused :: Int\nunused = 1\n",
        )
        .unwrap();
        fs::write(dir.join("B.purs"), "module B (main) where\n\nimport A as A\n\nmain :: Int\nmain = 1\n").unwrap();

        let code = run_cli(fix_opts(&dir, &[unused_exports::NAME]), Vec::new());

        let a = fs::read_to_string(dir.join("A.purs")).unwrap();
        // `render` and `defaultAlignment` stay: a class's members are used through its instances,
        // not by name, and dropping one from the export list would most likely not compile.
        assert_eq!(
            a,
            "module A (class CellDisplay, render, defaultAlignment) where\n\nclass CellDisplay v where\n  render :: v -> String\n  defaultAlignment :: v -> Int\n\nunused :: Int\nunused = 1\n",
            "{}",
            a
        );
        // `main` in B is still unused, so the run still reports findings.
        assert_eq!(code, EXIT_FINDINGS);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn fix_deletes_an_unused_module_when_nothing_imports_it() {
        let dir = temp_project("unused-module-delete");
        fs::write(dir.join("Dead.purs"), "module Dead (deadFn) where\n\ndeadFn :: Int\ndeadFn = 1\n").unwrap();
        fs::write(dir.join("Main.purs"), "module Main (main) where\n\nmain :: Int\nmain = 1\n").unwrap();

        fs::write(
            dir.join("hemlis-review.json"),
            r#"{ "files": ["*.purs"], "rules": { "no-unused-exports": { "roots-named": ["main"] } } }"#,
        )
        .unwrap();
        let opts = fix_opts(&dir, &[reachability::UNUSED_MODULES]);

        let code = run_cli(opts, Vec::new());

        assert!(!dir.join("Dead.purs").exists());
        assert_eq!(code, EXIT_OK);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn fix_keeps_an_unused_module_that_is_still_imported() {
        let dir = temp_project("unused-module-keep");
        fs::write(dir.join("Dead.purs"), "module Dead (deadFn) where\n\ndeadFn :: Int\ndeadFn = 1\n").unwrap();
        fs::write(
            dir.join("Main.purs"),
            "module Main (main) where\n\nimport Dead as Dead\n\nmain :: Int\nmain = 1\n",
        )
        .unwrap();

        fs::write(
            dir.join("hemlis-review.json"),
            r#"{ "files": ["*.purs"], "rules": { "no-unused-exports": { "roots-named": ["main"] } } }"#,
        )
        .unwrap();
        let opts = fix_opts(&dir, &[reachability::UNUSED_MODULES]);

        let code = run_cli(opts, Vec::new());

        assert!(dir.join("Dead.purs").exists());
        assert_eq!(code, EXIT_FINDINGS);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn delete_lines_takes_comment_and_one_blank() {
        let src = "a = 1\n\n-- | doc\n-- more\nb :: Int\nb = 2\n\nc = 3\n";
        let (lo, hi) = delete_lines_range(src, 4, 5).unwrap();
        let mut out = src.to_string();
        out.replace_range(lo..hi, "");
        assert_eq!(out, "a = 1\n\nc = 3\n");

        let src = "b = 2\n\nc = 3\n";
        let (lo, hi) = delete_lines_range(src, 0, 0).unwrap();
        let mut out = src.to_string();
        out.replace_range(lo..hi, "");
        assert_eq!(out, "c = 3\n");

        // Last block in the file: the blank line before it goes instead.
        let src = "a = 1\n\nb = 2\n";
        let (lo, hi) = delete_lines_range(src, 2, 2).unwrap();
        let mut out = src.to_string();
        out.replace_range(lo..hi, "");
        assert_eq!(out, "a = 1\n");
    }
}
