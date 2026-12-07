use crate::ast::{self, Ast, Pos};
use dashmap::DashMap;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;
use tracing::instrument;

#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, serde::Deserialize, serde::Serialize,
)]
pub enum Visibility {
    // Compact because every `Name` carries one; this is a start position, `Span::lo_compact`.
    Private((u32, u32)),
    Public,
}

/// The names a module resolved, by source range, for finding the one at a position. Kept as a
/// sorted `Vec` with compact positions because it holds an entry per identifier in the file.
#[derive(Debug, Default)]
pub struct ResolvedNames(Vec<(CompactPos, CompactPos, Name)>);

/// A position with `u32` line and column, for the structures that hold one per identifier.
type CompactPos = (u32, u32);

impl From<BTreeMap<(Pos, Pos), Name>> for ResolvedNames {
    fn from(m: BTreeMap<(Pos, Pos), Name>) -> Self {
        let narrow = |(l, c): Pos| (l as u32, c as u32);
        ResolvedNames(
            m.into_iter()
                .map(|((lo, hi), n)| (narrow(lo), narrow(hi), n))
                .collect(),
        )
    }
}

impl ResolvedNames {
    /// The last entry that starts before `pos`, if its range covers `pos`.
    pub fn at(&self, pos: Pos) -> Option<((Pos, Pos), Name)> {
        let p = (pos.0 as u32, pos.1 as u32);
        let i = self.0.partition_point(|(lo, hi, _)| (*lo, *hi) < (p, p));
        let (lo, hi, name) = self.0.get(i.checked_sub(1)?)?;
        if !(*lo <= p && p <= *hi) {
            return None;
        }
        let widen = |(l, c): (u32, u32)| (l as usize, c as usize);
        Some(((widen(*lo), widen(*hi)), *name))
    }
}

#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, serde::Deserialize, serde::Serialize,
)]
pub struct Name(pub Scope, pub ast::Ud, pub ast::Ud, pub Visibility);

impl Name {
    pub fn is(self, s: Scope, u: ast::Ud) -> bool {
        let Name(ss, _, uu, _) = self;
        ss == s && uu == u
    }

    pub fn show<'a>(&'a self, f: &'a impl Fn(&'a ast::Ud) -> String) -> String {
        let Name(ss, mm, uu, _) = self;
        format!("{:?} {}.{}", ss, f(mm), f(uu))
    }

    pub fn scope(&self) -> Scope {
        self.0
    }

    pub fn module(&self) -> ast::Ud {
        self.1
    }

    pub fn name(&self) -> ast::Ud {
        self.2
    }
}

#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, serde::Deserialize, serde::Serialize,
)]
pub enum Scope {
    Kind,
    Type,
    Class,
    Term,
    Module,
    Namespace,
    Label,
}

use Scope::*;

#[derive(Debug, Clone, Hash, Ord, PartialOrd, Eq, PartialEq)]
pub enum Export {
    // The trailing bool is `is_newtype`: whether the type was declared with `newtype` (exactly one
    // constructor, and `Coercible`). It is deliberately left out of `show()` so snapshots are
    // unaffected. (PAY-3260)
    ConstructorsSome(Name, Vec<Name>, bool),
    ConstructorsAll(Name, Vec<Name>, bool),
    Just(Name),
}

impl Export {
    pub fn show<'a>(&'a self, f: &'a impl Fn(&'a ast::Ud) -> String) -> String {
        match self {
            Export::ConstructorsSome(name, vec, _) => format!(
                "ConstructorsSome {} {:?}",
                name.show::<'a>(f),
                vec.iter().map(|n| n.show::<'a>(f)).collect::<Vec<_>>()
            ),
            Export::ConstructorsAll(name, vec, _) => format!(
                "ConstructorsAll {} {:?}",
                name.show(f),
                vec.iter().map(|n| n.show(f)).collect::<Vec<_>>()
            ),
            Export::Just(name) => format!("Just {}", name.show(f)),
        }
    }

    pub fn contains(&self, name: Name) -> bool {
        match self {
            Export::ConstructorsSome(n, xs, _) | Export::ConstructorsAll(n, xs, _) => {
                *n == name || xs.contains(&name)
            }
            Export::Just(n) => *n == name,
        }
    }

    pub fn names(&self) -> impl Iterator<Item = Name> + '_ {
        let (n, xs): (Name, &[Name]) = match self {
            Export::ConstructorsAll(n, xs, _) | Export::ConstructorsSome(n, xs, _) => (*n, xs),
            Export::Just(n) => (*n, &[]),
        };
        std::iter::once(n).chain(xs.iter().copied())
    }

    pub fn to_names(&self) -> Vec<Name> {
        match self {
            Export::ConstructorsAll(n, xs, _) | Export::ConstructorsSome(n, xs, _) => {
                [vec![*n], xs.to_vec()].concat()
            }
            Export::Just(n) => vec![*n],
        }
    }
}

/// A module's exports. Shared, so a module that imports another whole (most imports) points at its
/// list instead of holding a copy of it.
pub type ExportList = Arc<Vec<Export>>;

/// What an import brings in, as the lists it was built from. Iterating goes through them in order.
#[derive(Debug, Clone, Default)]
pub struct Imported {
    lists: Vec<ExportList>,
    len: usize,
}

impl Imported {
    pub fn iter(&self) -> impl Iterator<Item = &Export> {
        self.lists.iter().flat_map(|l| l.iter())
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    fn push(&mut self, list: ExportList) {
        self.len += list.len();
        self.lists.push(list);
    }

    /// Everything in `others`, in order, still sharing their lists.
    pub fn concat<'a>(others: impl IntoIterator<Item = &'a Imported>) -> Imported {
        let mut out = Imported::default();
        for o in others {
            out.lists.extend(o.lists.iter().cloned());
            out.len += o.len;
        }
        out
    }
}

/// Where in `N::imports` (module, export, member) an imported name sits; orders like a scan does.
type ImportPos = (ast::Ud, usize, usize);
type FxHashMap<K, V> = HashMap<K, V, crate::hash::FxBuild>;
type ImportsByName = FxHashMap<(Scope, ast::Ud), (ImportPos, Name)>;

// Deliberately not `Copy` so you always use it right
#[derive(Debug)]
pub struct Sf(usize);

#[derive(Debug)]
pub enum NRerrors {
    Unknown(Scope, Option<ast::Ud>, ast::Ud, ast::Span),
    NameConflict(BTreeSet<Name>, ast::Span),
    MultipleDefinitions(Name, ast::Span, ast::Span),
    NotAConstructor(Name, ast::ProperName),
    NoConstructors(Name, ast::Span),
    NotExportedOrDoesNotExist(ast::Ud, Scope, ast::Ud, ast::Span),
    CannotImportSelf(ast::Span),
    CouldNotFindImport(ast::Ud, ast::Span),
    ImportDoesNothing(ast::Ud, ast::Span),
    //
    UnusedImport(Scope, ast::Ud, ast::Span),
    UnusedImportQualified(ast::Ud, ast::Span),
    UnusedImportUnqualified(ast::Ud, ast::Span),
    UnusedImportedConstructor(ast::Ud, ast::Span),
    UnusedImportTypeAndConstructor(ast::Ud, Vec<Name>, ast::Span),
    // `import M (Type(..))` / `import M (Type(A, B))` where the type is used but none of its
    // constructors are. The first span is the type name (where the diagnostic/action anchors),
    // the second is the region to delete to drop the constructor list. (PAY-3260)
    UnusedImportedConstructorsAll(ast::Ud, ast::Span, ast::Span),
    UnusedLocal(Name, ast::Span),
    UnusedDefinition(Name, DefineSpans),
    UnusedConstructor(Name, ast::Span),
}

#[derive(Debug, Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
pub enum Sort {
    Def,
    Def2,
    Ref,
    Import,
    Export,
}

impl Sort {
    pub fn is_def_or_ref(&self) -> bool {
        matches!(self, Sort::Def | Sort::Ref)
    }

    pub fn is_ref(&self) -> bool {
        matches!(self, Sort::Ref | Sort::Export)
    }
}

#[derive(Debug, Clone, Ord, Eq, PartialEq, PartialOrd)]
pub struct DefineSpans {
    pub name: ast::Span,
    pub sig: Option<ast::Span>,
    pub body: Vec<ast::Span>,
}

impl DefineSpans {
    fn new(name: ast::Span) -> Self {
        Self {
            name,
            sig: None,
            body: Vec::new(),
        }
    }

    pub fn span(&self) -> ast::Span {
        self.name.merge(self.sig.span()).merge(self.body.span())
    }
}

#[derive(Debug)]
pub struct N<'s> {
    pub me: ast::Ud,

    pub global_exports: &'s DashMap<ast::Ud, ExportList>,
    pub global_usages: BTreeMap<Name, BTreeSet<(ast::Span, Sort)>>,

    pub references: BTreeMap<Name, BTreeSet<(ast::Span, Sort)>>,

    pub errors: Vec<NRerrors>,

    pub resolved: BTreeMap<(Pos, Pos), Name>,
    pub exports: Vec<Export>,

    pub constructors: BTreeMap<Name, BTreeSet<Name>>,

    // Type Names that were declared with `newtype` (as opposed to `data`). Used to keep `(..)`
    // when the type may be needed for `Coercible`/`Data.Newtype`. (PAY-3260)
    pub newtypes: BTreeSet<Name>,

    // Type constructor Uds that appear in a `derive`/`derive newtype` head in this module.
    // Standalone deriving (e.g. `derive instance Generic MyType _`) requires the type's data
    // constructors to be in scope even though they are never named syntactically, so we must not
    // suggest removing `(..)` for such a type. (PAY-3260)
    pub derived_types: BTreeSet<ast::Ud>,

    pub defines: BTreeMap<Name, DefineSpans>,
    pub locals: Vec<Name>,
    pub imports: BTreeMap<Option<ast::Ud>, BTreeMap<ast::Ud, Imported>>,
    // Lookup index over `imports`: per alias, `(scope, name)` -> the name a scan of `imports` in
    // order (module, then export, then member) would find first. Kept in sync by `add_imported`.
    import_index: FxHashMap<Option<ast::Ud>, ImportsByName>,

    // Term-scope names declared as members of a `class`: used through instances, not by name, so
    // `no-unused-exports` must never report them and `--fix` must never drop them from the
    // export list (PureScript requires a class's members to be exported along with it). (PAY-4506)
    pub class_members: BTreeSet<Name>,

    // NOTE[et]: Do not like this flag - at all!
    pub self_is_exported: bool,

    // Operator -> the name it aliases (`infix 4 lessThan as <` gives `<` -> `lessThan`), so a use
    // of the operator can count as a use of the target.
    pub operator_aliases: BTreeMap<Name, Name>,
}

impl<'s> N<'s> {
    pub fn new(me: ast::Ud, global_exports: &'s DashMap<ast::Ud, ExportList>) -> Self {
        Self {
            me,
            references: BTreeMap::new(),

            global_exports,
            global_usages: BTreeMap::new(),

            errors: Vec::new(),
            resolved: BTreeMap::new(),
            exports: Vec::new(),
            constructors: BTreeMap::new(),
            newtypes: BTreeSet::new(),
            derived_types: BTreeSet::new(),
            imports: BTreeMap::new(),
            import_index: FxHashMap::default(),
            defines: BTreeMap::new(),
            locals: Vec::new(),
            class_members: BTreeSet::new(),

            self_is_exported: false,
            operator_aliases: BTreeMap::new(),
        }
    }

    #[instrument(level = "trace", skip(self))]
    fn is_used(&self, name: &Name) -> bool {
        (if let Some(usages) = self.references.get(name) {
            usages.iter().any(|(_, sort)| sort.is_ref())
        } else {
            false
        }) || (if let Some(usages) = self.global_usages.get(name) {
            usages.iter().any(|(_, sort)| sort.is_ref())
        } else {
            false
        })
    }

    #[instrument(level = "trace", skip(self))]
    fn check_imports(
        &mut self,
        ast::ImportDecl {
            start: _,
            from,
            hiding: _,
            names,
            to,
            end: _,
        }: &ast::ImportDecl,
    ) {
        if from.0 .0 == ast::Ud::new("Prim") {
            return;
        }
        let from_name = Name(Scope::Module, from.0 .0, from.0 .0, Visibility::Public);
        if let Some(usages) = self.global_usages.get(&from_name)
            && usages.iter().any(|(_, sort)| sort == &Sort::Export)
        {
            return;
        }
        if let Some(to) = to {
            let n = to.0 .0;
            let s = to.0 .1;
            let to_name = Name(Scope::Namespace, self.me, n, Visibility::Public);
            if let Some(usages) = self.references.get(&to_name) {
                if usages.iter().any(|(_, sort)| sort == &Sort::Export) {
                    return;
                }
                if usages.iter().all(|(_, sort)| sort == &Sort::Import) {
                    self.errors
                        .push(NRerrors::UnusedImportQualified(n, s.entire_line()));
                }
            }
        }

        if !names.is_none() {
            let valid: ExportList = self
                .global_exports
                .get(&from.0 .0)
                .map(|x| x.value().clone())
                .unwrap_or_default();

            let mut is_entire_thing_unused = true;
            for import in names.iter().flatten() {
                let is_used = |scope: Scope, x: ast::Ud| -> bool {
                    valid.iter().any(|n| match n {
                        Export::Just(name)
                        | Export::ConstructorsSome(name, _, _)
                        | Export::ConstructorsAll(name, _, _)
                            if name.is(scope, x) =>
                        {
                            self.is_used(name)
                        }
                        _ => false,
                    })
                };
                match import {
                    ast::Import::Value(s, ast::Name(ast::S(x, _)))
                    | ast::Import::Symbol(s, ast::Symbol(ast::S(x, _))) => {
                        if !is_used(Term, *x) {
                            self.errors.push(NRerrors::UnusedImport(Term, *x, *s));
                        } else {
                            is_entire_thing_unused = false;
                        }
                    }
                    ast::Import::TypSymbol(s, ast::Symbol(ast::S(x, _)))
                    | ast::Import::Typ(s, ast::ProperName(ast::S(x, _))) => {
                        if !is_used(Type, *x) {
                            self.errors.push(NRerrors::UnusedImport(Type, *x, *s));
                        } else {
                            is_entire_thing_unused = false;
                        }
                    }
                    ast::Import::Class(s, ast::ProperName(ast::S(x, _))) => {
                        if !is_used(Class, *x) {
                            self.errors.push(NRerrors::UnusedImport(Class, *x, *s));
                        } else {
                            is_entire_thing_unused = false;
                        }
                    }
                    ast::Import::TypDat(_s, proper_name, data_member) => {
                        if let Some((ty_unused, fields, is_newtype)) =
                            valid.iter().find_map(|n| match n {
                                Export::ConstructorsSome(name, fields, is_newtype)
                                | Export::ConstructorsAll(name, fields, is_newtype)
                                    if name.is(Type, proper_name.0 .0) =>
                                {
                                    Some((!self.is_used(name), fields, *is_newtype))
                                }
                                _ => None,
                            })
                        {
                            match data_member {
                                ast::DataMember::All(all_span) => {
                                    let all_unused = fields.iter().all(|name| !self.is_used(name));
                                    if all_unused && ty_unused {
                                        self.errors.push(NRerrors::UnusedImportTypeAndConstructor(
                                            proper_name.0 .0,
                                            fields.clone(),
                                            import.span(),
                                        ));
                                    } else if all_unused
                                        // Only offer to drop `(..)` when it is safe to do so
                                        // syntactically. A `newtype` may need its constructor in
                                        // scope for `Coercible`/`Data.Newtype`, and a type that is
                                        // standalone-`derive`d here needs its constructors too —
                                        // neither names the constructor, so we keep `(..)` in those
                                        // cases. A `data` type that is never derived is safe,
                                        // regardless of how many constructors it has. (PAY-3260)
                                        && !is_newtype
                                        && !self.derived_types.contains(&proper_name.0.0)
                                    {
                                        is_entire_thing_unused = false;
                                        let del_span = match (
                                            proper_name.0 .1.parts(),
                                            all_span.parts(),
                                        ) {
                                            (Some((fi, _, name_hi)), Some((_, _, all_hi))) => {
                                                ast::Span::known(fi, name_hi, all_hi)
                                            }
                                            _ => *all_span,
                                        };
                                        // Anchor the diagnostic/action over the whole `Type(..)`
                                        // so it triggers with the cursor anywhere on it, including
                                        // the `(..)`. The deletion itself only removes the `(..)`.
                                        let anchor_span = proper_name.0 .1.merge(*all_span);
                                        self.errors.push(NRerrors::UnusedImportedConstructorsAll(
                                            proper_name.0 .0,
                                            anchor_span,
                                            del_span,
                                        ));
                                    } else {
                                        is_entire_thing_unused = false;
                                    }
                                }
                                ast::DataMember::Some(mem) => {
                                    let fields: Vec<Name> = mem
                                        .iter()
                                        .filter_map(|m| {
                                            fields
                                                .iter()
                                                .find(|name| name.name() == m.0 .0)
                                                .copied()
                                        })
                                        .collect();
                                    let all_unused = fields.iter().all(|name| !self.is_used(name));
                                    if ty_unused || !all_unused {
                                        is_entire_thing_unused = false;
                                    }
                                    if !all_unused {
                                        for m in mem {
                                            if let Some(name) =
                                                fields.iter().find(|name| name.name() == m.0 .0)
                                                && !self.is_used(name)
                                            {
                                                self.errors.push(
                                                    NRerrors::UnusedImportedConstructor(
                                                        m.0 .0, m.0 .1,
                                                    ),
                                                );
                                            }
                                        }
                                    } else if all_unused && ty_unused {
                                        self.errors.push(NRerrors::UnusedImportTypeAndConstructor(
                                            proper_name.0 .0,
                                            fields.clone(),
                                            import.span(),
                                        ));
                                    }
                                }
                            };
                        }
                    }
                }
            }
            if is_entire_thing_unused {
                self.errors.push(NRerrors::UnusedImportUnqualified(
                    from.0 .0,
                    names.span().merge(from.span()).entire_line(),
                ));
            }
        }
    }

    #[instrument(level = "trace", skip(self))]
    fn push(&mut self) -> Sf {
        Sf(self.locals.len())
    }

    #[instrument(level = "trace", skip(self))]
    fn pop(&mut self, Sf(l): Sf, end: ast::Span) {
        for n in self.locals.iter().skip(l) {
            if n.scope() != Scope::Type
                && !n.name().starts_with_underscore()
                && !(n.name().is_proper() && n.scope() == Scope::Term)
                && self
                    .references
                    .get(n)
                    .map(|x| {
                        x.iter()
                            .filter_map(|(x, s)| if s.is_ref() { Some(x) } else { None })
                            .collect::<BTreeSet<_>>()
                            .is_empty()
                    })
                    .unwrap_or(false)
            {
                let at = self.defines.get(n).unwrap().name;
                let out = self.defines.get_mut(n).unwrap();
                out.body.push(ast::Span::from_to(at, end));
                self.errors.push(NRerrors::UnusedLocal(*n, at));
            }
        }
        self.locals.truncate(l)
    }

    #[instrument(level = "trace", skip(self))]
    fn def(&mut self, word: ast::Span, entire: ast::Span, name: Name, ignore_error: bool) {
        match self.defines.entry(name) {
            std::collections::btree_map::Entry::Vacant(v) => {
                let mut s = DefineSpans::new(word);
                s.sig = Some(entire);
                v.insert(s);
                self.add_usage(name, word, Sort::Def);
            }
            std::collections::btree_map::Entry::Occupied(mut v) => {
                v.get_mut().body.push(entire);
                if !ignore_error {
                    self.errors
                        .push(NRerrors::MultipleDefinitions(*v.key(), v.get().name, word));
                }
                self.add_usage(name, word, Sort::Def2);
            }
        }
    }

    #[instrument(level = "trace", skip(self))]
    fn def_global(
        &mut self,
        scope: Scope,
        ud: ast::Ud,
        word: ast::Span,
        entire: ast::Span,
        is_redecl: bool,
    ) {
        let name = Name(scope, self.me, ud, Visibility::Public);
        self.def(word, entire, name, is_redecl)
    }

    #[instrument(level = "trace", skip(self))]
    fn def_local(&mut self, scope: Scope, u: ast::Ud, word: ast::Span, entire: ast::Span) {
        let name = Name(scope, self.me, u, Visibility::Private(entire.lo_compact()));
        self.locals.push(name);

        self.def(word, entire, name, false)
    }

    #[instrument(level = "trace", skip(self))]
    fn add_usage(&mut self, name: Name, word: ast::Span, sort: Sort) {
        self.resolved.insert((word.lo(), word.hi()), name);
        self.record_usage(name, word, sort);
    }

    fn resolved_at(&self, word: ast::Span) -> Option<Name> {
        self.resolved.get(&(word.lo(), word.hi())).copied()
    }

    fn record_usage(&mut self, name: Name, word: ast::Span, sort: Sort) {
        if name.1 == self.me {
            self.references
                .entry(name)
                .or_default()
                .insert((word, sort));
        } else {
            self.global_usages
                .entry(name)
                .or_default()
                .insert((word, sort));
        }
    }

    // `do`/`ado` desugar to `bind`/`discard` and `apply`/`map`/`pure` from the qualifying module
    // (or whatever is in scope when unqualified). Count those as used, at the keyword, without
    // reporting anything when they do not resolve; the compiler already does that.
    fn use_desugared(&mut self, m: Option<ast::Ud>, name: &str, at: ast::Span) {
        if let Some(found) = self.resolve_inner(Term, m, ast::Ud::new(name)) {
            self.record_usage(found, at, Sort::Ref);
        }
    }

    #[instrument(level = "trace", skip(self))]
    fn resolve(&mut self, scope: Scope, m: Option<ast::Ud>, n: ast::S<ast::Ud>) -> Option<Name> {
        let s = n.1;
        let n = n.0;
        let found = self.resolve_inner(scope, m, n);
        match found {
            Some(name) => self.add_usage(name, s, Sort::Ref),
            None => self.errors.push(NRerrors::Unknown(scope, m, n, s)),
        }
        found
    }

    #[instrument(level = "trace", skip(self))]
    fn resolveq(&mut self, scope: Scope, m: Option<ast::Qual>, n: ast::S<ast::Ud>) -> Option<Name> {
        let s = n.span().merge(m.span());
        match m {
            Some(m) => {
                let ns_span = m.0 .1;
                match self.resolve_inner(Namespace, None, m.0 .0) {
                    Some(name) => self.add_usage(name, ns_span, Sort::Ref),
                    None => {
                        self.errors
                            .push(NRerrors::Unknown(scope, Some(m.0 .0), n.0, s));
                        return None;
                    }
                }
                self.resolve(scope, Some(m.0 .0), n)
            }
            None => self.resolve(scope, None, n),
        }
    }

    #[instrument(level = "trace", skip(self))]
    fn find_local(&self, ss: Scope, n: ast::Ud) -> Option<Name> {
        self.locals
            .iter()
            .rfind(|x| x.name() == n && x.scope() == ss)
            .copied()
    }

    #[instrument(level = "trace", skip(self))]
    // For `A.B.C.foo` does `A.B.C` resolve to the module - or does it resolve to `foo`?
    fn resolve_inner(&self, ss: Scope, m: Option<ast::Ud>, n: ast::Ud) -> Option<Name> {
        // NOTE: There's a strict hirarcy in purs where names are resolved
        //  1. Locals - trumps everything
        //  2. Globals from module
        //  3. Imports
        //  It doesn't matter if the import is into the global namespace - it's fine to shadow them
        //  according to purs.
        // Each step yields at most one name, so the first hit is the answer.
        if m.is_none() {
            if let Some(local) = self.find_local(ss, n) {
                return Some(local);
            }
            let own = Name(ss, self.me, n, Visibility::Public);
            if self.defines.contains_key(&own) {
                return Some(own);
            }
        }
        self.import_index
            .get(&m)
            .and_then(|x| x.get(&(ss, n)))
            .map(|(_, name)| *name)
    }

    #[instrument(level = "trace", skip(self))]
    fn export(&mut self, ex: &ast::Export) {
        use Export::*;
        match ex {
            ast::Export::Value(v) => {
                if let Some(n) = self.resolve(Term, None, v.0) {
                    self.add_usage(n, v.0 .1, Sort::Export);
                    self.exports.push(Just(n))
                }
            }
            ast::Export::Symbol(v) => {
                if let Some(n) = self.resolve(Term, None, v.0) {
                    self.add_usage(n, v.0 .1, Sort::Export);
                    self.exports.push(Just(n))
                }
            }
            ast::Export::Typ(v) => {
                if let Some(n) = self.resolve(Type, None, v.0) {
                    self.add_usage(n, v.0 .1, Sort::Export);
                    self.exports.push(Just(n))
                }
            }
            ast::Export::TypSymbol(v) => {
                if let Some(n) = self.resolve(Type, None, v.0) {
                    self.add_usage(n, v.0 .1, Sort::Export);
                    self.exports.push(Just(n))
                }
            }
            ast::Export::Class(v) => {
                if let Some(n) = self.resolve(Class, None, v.0) {
                    self.add_usage(n, v.0 .1, Sort::Export);
                    self.exports.push(Just(n))
                }
            }
            ast::Export::TypDat(v, ds) => {
                if let Some(name) = self.resolve(Type, None, v.0) {
                    self.add_usage(name, v.0 .1, Sort::Export);
                }
                let x = Name(Type, self.me, v.0 .0, Visibility::Public);
                let ms = match self.constructors.get(&x) {
                    None => {
                        self.errors.push(NRerrors::NoConstructors(x, v.0 .1));
                        return;
                    }
                    Some(ms) => ms.clone(),
                };
                let is_newtype = self.newtypes.contains(&x);
                let out = match ds {
                    ast::DataMember::All(_) => {
                        ConstructorsAll(x, ms.iter().copied().collect(), is_newtype)
                    }
                    ast::DataMember::Some(ns) => ConstructorsSome(
                        x,
                        ns.iter()
                            .filter_map(|m| match ms.iter().find(|a| a.2 == m.0 .0) {
                                Some(a) => {
                                    if let Some(name) = self.resolve(a.0, None, m.0) {
                                        self.add_usage(name, m.0 .1, Sort::Export);
                                    }
                                    Some(*a)
                                }
                                None => {
                                    self.errors.push(NRerrors::NotAConstructor(x, *m));
                                    None
                                }
                            })
                            .collect(),
                        is_newtype,
                    ),
                };
                self.exports.push(out);
            }

            ast::Export::Module(v) if v.0 .0 == self.me => {
                self.export_self();
            }
            ast::Export::Module(v) => {
                if let Some(ns) = self.imports.get(&Some(v.0 .0)).cloned() {
                    self.add_usage(
                        Name(Namespace, self.me, v.0 .0, Visibility::Public),
                        v.0 .1,
                        Sort::Export,
                    );
                    self.exports
                        .extend(ns.values().flat_map(|i| i.iter()).cloned());
                } else {
                    let name = Name(Scope::Module, v.0 .0, v.0 .0, Visibility::Public);
                    self.add_usage(name, v.0 .1, Sort::Export);
                    // Module exports export everything that's ever imported from a module -
                    // right?
                    let imports = self
                        .imports
                        .values()
                        .flatten()
                        .filter(|(x, _)| **x == v.0 .0)
                        .collect::<Vec<_>>();
                    if imports.is_empty() {
                        self.errors.push(NRerrors::Unknown(
                            Scope::Module,
                            Some(v.0 .0),
                            v.0 .0,
                            v.0 .1,
                        ));
                    } else {
                        for (_, is) in imports.into_iter() {
                            self.exports.extend(is.iter().cloned());
                        }
                    }
                }
            }
        }
    }

    #[instrument(level = "trace", skip(self))]
    fn export_self(&mut self) {
        self.self_is_exported = true;
        let cs: BTreeSet<_> = self.constructors.values().flatten().collect();
        for name @ Name(s, m, _, v) in self.defines.keys() {
            if *v != Visibility::Public {
                continue;
            }
            if *m != self.me {
                continue;
            }
            if !matches!(s, Scope::Class | Scope::Term | Scope::Type) {
                continue;
            }
            if let Some(co) = self.constructors.get(name) {
                self.exports.push(Export::ConstructorsAll(
                    *name,
                    co.iter().copied().collect::<Vec<_>>(),
                    self.newtypes.contains(name),
                ))
            } else if !cs.contains(name) {
                self.exports.push(Export::Just(*name))
            }
        }
    }

    #[instrument(level = "trace", skip(self))]
    /// Appends `items` to what `from` brings in under `alias`, keeping `import_index` in sync.
    fn add_imported(&mut self, alias: Option<ast::Ud>, from: ast::Ud, items: ExportList) {
        let entry = self
            .imports
            .get_mut(&alias)
            .expect("Checked earlier")
            .get_mut(&from)
            .expect("Checked earlier");
        let base = entry.len();
        let index = self.import_index.entry(alias).or_default();
        // Growing a table rehashes every name in it; most imports bring in many.
        index.reserve(items.len());
        for (i, item) in items.iter().enumerate() {
            for (j, name) in item.names().enumerate() {
                let Name(s, _, u, _) = name;
                let pos = (from, base + i, j);
                match index.entry((s, u)) {
                    std::collections::hash_map::Entry::Vacant(v) => {
                        v.insert((pos, name));
                    }
                    std::collections::hash_map::Entry::Occupied(mut o) => {
                        if pos < o.get().0 {
                            o.insert((pos, name));
                        }
                    }
                }
            }
        }
        entry.push(items);
    }

    fn import(
        &mut self,
        import @ ast::ImportDecl {
            start: _,
            from,
            hiding,
            names,
            to,
            end: _,
        }: &ast::ImportDecl,
    ) {
        // NOTE: I've decided the export isn't a usage - it's annoying to see references that
        // aren't really used.
        let name = Name(Module, from.0 .0, from.0 .0, Visibility::Public);
        self.add_usage(name, from.0 .1, Sort::Ref);
        let import_name = to.map(|x| x.0 .0);
        self.imports
            .entry(import_name)
            .or_default()
            .entry(from.0 .0)
            .or_default();
        if let Some(b) = to {
            self.def_global(Namespace, b.0 .0, b.0 .1, b.0 .1, true);
        }
        if from.0 .0 == self.me {
            self.errors.push(NRerrors::CannotImportSelf(import.span()));
            return;
        }
        if !self.global_exports.contains_key(&from.0 .0) {
            self.errors
                .push(NRerrors::CouldNotFindImport(from.0 .0, from.0 .1));
            return;
        }
        if names.as_ref().map(|x| x.is_empty()).unwrap_or(false)
            && to.is_none()
            && from.0 .0 != ast::Ud::new("Prim")
        {
            self.errors.push(NRerrors::ImportDoesNothing(
                from.0 .0,
                from.0 .1.entire_line(),
            ));
        }
        // Read the module's exports in place: cloning all of them per import is wasted work, as
        // only the imported ones are kept. The lock is held just while `items` is computed, and
        // nothing in here takes it again.
        let global_exports = self.global_exports;
        let guard = global_exports.get(&from.0 .0);
        let exports: &[Export] = guard.as_ref().map_or(&[], |g| g.value().as_slice());
        let items: ExportList = if names.is_none() {
            // Only a `hiding` list ever looks names up, so don't index the exports without one.
            let valid: BTreeMap<_, _> = if hiding.is_empty() {
                BTreeMap::new()
            } else {
                exports
                    .iter()
                    .flat_map(|x| x.names())
                    .map(|name @ Name(s, _, u, _)| ((s, u), name))
                    .collect()
            };
            let hiding = hiding
                .iter()
                .filter_map(|x| {
                    let (s, u) = match x {
                        ast::Import::Value(_, x) => (Term, x.0),
                        ast::Import::Symbol(_, x) => (Term, x.0),
                        ast::Import::Typ(_, x) => (Type, x.0),
                        // NOTE[et]: It's bug compatible with purs to not hide the members
                        ast::Import::TypDat(_, x, ast::DataMember::All(_)) => (Type, x.0),
                        // These are not references in hiding since they don't do anything.
                        ast::Import::TypDat(_, x, ast::DataMember::Some(_)) => (Type, x.0),
                        ast::Import::TypSymbol(_, x) => (Type, x.0),
                        ast::Import::Class(_, x) => (Class, x.0),
                    };
                    if let Some(n) = valid.get(&(s, u.0)) {
                        self.add_usage(*n, u.1, Sort::Import);
                        // NOTE[et]: This is bug-compatible with purs
                        if matches!(x, ast::Import::TypDat(_, _, ast::DataMember::Some(_))) {
                            return None;
                        }
                        Some((s, u.0))
                    } else {
                        self.errors
                            .push(NRerrors::NotExportedOrDoesNotExist(from.0 .0, s, u.0, u.1));
                        None
                    }
                })
                .collect::<BTreeSet<_>>();
            match guard.as_ref() {
                // Importing a module whole: share its list.
                Some(g) if hiding.is_empty() => g.value().clone(),
                _ => Arc::new(
                    exports
                        .iter()
                        .filter(|x| x.names().all(|Name(s, _, n, _)| !hiding.contains(&(s, n))))
                        .cloned()
                        .collect(),
                ),
            }
        } else {
            Arc::new(
                names
                    .iter()
                    .flatten()
                    .filter_map(|i| self.import_part(i, from.0 .0, exports))
                    .collect(),
            )
        };
        drop(guard);
        self.add_imported(import_name, from.0 .0, items);
    }

    #[instrument(level = "trace", skip(self, valid))]
    fn import_part(&mut self, i: &ast::Import, from: ast::Ud, valid: &[Export]) -> Option<Export> {
        let mut export_as = |scope: Scope, x: ast::Ud, s: ast::Span| -> Option<Export> {
            if let out @ Some(_) = valid.iter().find_map(|n| match n {
                Export::Just(name)
                | Export::ConstructorsSome(name, _, _)
                | Export::ConstructorsAll(name, _, _)
                    if name.is(scope, x) =>
                {
                    self.add_usage(*name, s, Sort::Import);
                    Some(Export::Just(*name))
                }
                _ => None,
            }) {
                out
            } else {
                self.errors
                    .push(NRerrors::NotExportedOrDoesNotExist(from, scope, x, s));
                None
            }
        };

        Some(match i {
            ast::Import::Value(_, ast::Name(ast::S(x, s)))
            | ast::Import::Symbol(_, ast::Symbol(ast::S(x, s))) => export_as(Term, *x, *s)?,
            ast::Import::TypSymbol(_, ast::Symbol(ast::S(x, s)))
            | ast::Import::Typ(_, ast::ProperName(ast::S(x, s))) => export_as(Type, *x, *s)?,
            ast::Import::Class(_, ast::ProperName(ast::S(x, s))) => export_as(Class, *x, *s)?,
            ast::Import::TypDat(_, x, ast::DataMember::All(_)) => {
                if let Some(out) = valid.iter().find_map(|n| match n {
                    out @ (Export::ConstructorsSome(name, _, _)
                    | Export::ConstructorsAll(name, _, _))
                        if name.is(Type, x.0 .0) =>
                    {
                        self.add_usage(*name, x.0 .1, Sort::Import);
                        Some(out)
                    }
                    _ => None,
                }) {
                    out.clone()
                } else {
                    self.errors.push(NRerrors::NotExportedOrDoesNotExist(
                        from, Type, x.0 .0, x.0 .1,
                    ));
                    return None;
                }
            }
            ast::Import::TypDat(_, x, ast::DataMember::Some(cs)) => {
                if let Some((name, es, is_newtype)) = valid.iter().find_map(|n| match n {
                    Export::ConstructorsSome(name, cs, is_newtype)
                    | Export::ConstructorsAll(name, cs, is_newtype)
                        if name.is(Type, x.0 .0) =>
                    {
                        self.add_usage(*name, x.0 .1, Sort::Import);
                        Some((name, cs, *is_newtype))
                    }
                    _ => None,
                }) {
                    let es = es
                        .iter()
                        .map(|n @ Name(_, _, x, _)| (x, n))
                        .collect::<BTreeMap<_, _>>();
                    let cs = cs
                        .iter()
                        .filter_map(|n| {
                            if let Some(xx) = es.get(&n.0 .0) {
                                self.add_usage(**xx, n.0 .1, Sort::Import);
                                Some(**xx)
                            } else {
                                self.errors.push(NRerrors::NotExportedOrDoesNotExist(
                                    from, Term, n.0 .0, n.0 .1,
                                ));
                                None
                            }
                        })
                        .collect();
                    Export::ConstructorsSome(*name, cs, is_newtype)
                } else {
                    self.errors.push(NRerrors::NotExportedOrDoesNotExist(
                        from, Type, x.0 .0, x.0 .1,
                    ));
                    return None;
                }
            }
        })
    }

    #[instrument(level = "trace", skip(self, dec))]
    // NOTE: This is needs to be split into two passes - one for the initial declarations and
    // one for inner declarations - since there is no order here. One could also push these
    // references first and check them later - saying where the same declaration is used in e.g
    // error messages.
    fn decl_first(&mut self, dec: &ast::Decl, is_redecl: bool) {
        // I skipped references in Kinds for now - not because it's hard but because I
        // want a demo ASAP and it has little value.
        //
        // NOTE: There's a sneaky bug here, where multiple kind definitions don't cause an error. I
        // don't think this will be that annoying - but it requires more through analysis to
        // resolve. There's also the case with term-definitions where there can be guards - this
        // requires more sophisticated checking. (Or just returning None if it's a catch-all?)
        match dec {
            ast::Decl::DataKind(d, _) => {
                self.def_global(Type, d.0 .0, d.0 .1, dec.span(), is_redecl);
            }
            ast::Decl::Data(d, _, cs) => {
                self.def_global(Type, d.0 .0, d.0 .1, dec.span(), is_redecl);
                let mut cons = BTreeSet::new();
                for c in cs {
                    // The "entire" span must cover the constructor's fields too, not just
                    // its name - otherwise hover (which renders whole source lines between
                    // this span's start and end line) truncates a multi-line constructor
                    // down to just the line its name sits on.
                    self.def_global(
                        Term,
                        c.0 .0 .0,
                        c.0 .0 .1,
                        c.0 .0 .1.merge(c.1.span()),
                        false,
                    );
                    cons.insert(Name(Term, self.me, c.0 .0 .0, Visibility::Public));
                }
                self.constructors
                    .insert(Name(Type, self.me, d.0 .0, Visibility::Public), cons);
            }
            ast::Decl::TypeKind(d, _) => {
                self.def_global(Type, d.0 .0, d.0 .1, dec.span(), is_redecl);
            }
            ast::Decl::Type(d, _, _) => {
                self.def_global(Type, d.0 .0, d.0 .1, dec.span(), is_redecl);
                // Bug compatible with the Purs-compiler
                self.constructors.insert(
                    Name(Type, self.me, d.0 .0, Visibility::Public),
                    BTreeSet::new(),
                );
            }
            ast::Decl::NewTypeKind(d, _) => {
                self.def_global(Type, d.0 .0, d.0 .1, dec.span(), is_redecl);
            }
            ast::Decl::NewType(d, _, c, ty) => {
                self.def_global(Type, d.0 .0, d.0 .1, dec.span(), is_redecl);
                // See the matching comment in `Decl::Data`: the wrapped type must be
                // included so hover doesn't truncate a multi-line (e.g. record) newtype
                // body down to just the line the constructor name sits on.
                self.def_global(Term, c.0 .0, c.0 .1, c.0 .1.merge(ty.span()), false);
                let ty = Name(Type, self.me, d.0 .0, Visibility::Public);
                self.newtypes.insert(ty);
                self.constructors
                    .insert(ty, [Name(Term, self.me, c.0 .0, Visibility::Public)].into());
            }
            ast::Decl::ClassKind(d, _) => {
                self.def_global(Class, d.0 .0, d.0 .1, dec.span(), is_redecl);
            }
            ast::Decl::Class(_, d, _, _, mem) => {
                self.def_global(Class, d.0 .0, d.0 .1, dec.span(), is_redecl);
                for mem @ ast::ClassMember(name, _) in mem.iter() {
                    self.def_global(Term, name.0 .0, name.0 .1, mem.span(), false);
                    self.class_members.insert(Name(Term, self.me, name.0 .0, Visibility::Public));
                }
            }
            ast::Decl::Foreign(d, _) => {
                self.def_global(Term, d.0 .0, d.0 .1, dec.span(), false);
            }
            ast::Decl::ForeignData(d, _) => {
                self.def_global(Type, d.0 .0, d.0 .1, dec.span(), false);
            }
            ast::Decl::Fixity(_, _, _, o) => {
                self.def_global(Term, o.0 .0, o.0 .1, dec.span(), false);
            }
            ast::Decl::FixityTyp(_, _, _, o) => {
                self.def_global(Type, o.0 .0, o.0 .1, dec.span(), false);
            }
            ast::Decl::Sig(d, _) => {
                self.def_global(Term, d.0 .0, d.0 .1, dec.span(), false);
            }
            ast::Decl::Def(d, _, _) => {
                self.def_global(Term, d.0 .0, d.0 .1, dec.span(), is_redecl);
            }
            ast::Decl::Instance(_, _, _) => (),
            ast::Decl::Derive(_, _) => (),
            ast::Decl::Role(_, _) => (),
        }
    }

    #[instrument(level = "trace", skip(self, d))]
    fn decl_body(&mut self, d: &ast::Decl) {
        // TODO: Kind signatures
        match d {
            ast::Decl::DataKind(_, k) => {
                self.typ(k);
            }
            ast::Decl::Data(_, xs, cs) => {
                let sf = self.push();
                self.typ_var_bindings(xs);
                for c in cs {
                    for t in c.1.iter() {
                        self.typ(t);
                    }
                }
                self.pop(sf, cs.span());
            }
            ast::Decl::TypeKind(_, k) => {
                self.typ(k);
            }
            ast::Decl::Type(_, xs, t) => {
                let sf = self.push();
                self.typ_var_bindings(xs);
                self.typ(t);
                self.pop(sf, t.span());
            }
            ast::Decl::NewTypeKind(_, k) => {
                self.typ(k);
            }
            ast::Decl::NewType(_, xs, _, t) => {
                let sf = self.push();
                self.typ_var_bindings(xs);
                self.typ(t);
                self.pop(sf, t.span());
            }
            ast::Decl::ClassKind(_, k) => {
                self.typ(k);
            }
            ast::Decl::Class(cs, _, xs, deps, mem) => {
                let sf = self.push();
                self.typ_var_bindings(xs);
                for ast::FunDep(a, b) in deps.iter().flatten() {
                    for n in a.iter().chain(b.iter()) {
                        self.resolve(Type, None, n.0);
                    }
                }
                for c in cs.iter().flat_map(|c| c.iter()) {
                    self.constraint(c);
                }
                for ast::ClassMember(_, typ) in mem.iter() {
                    let sf = self.push();
                    self.typ(typ);
                    self.pop(sf, typ.span());
                }
                self.pop(sf, mem.span());
            }
            ast::Decl::Instance(_, head, bindings) => {
                let sf = self.push();
                let u = self.inst_head(head);
                let grouped = group_by(bindings.iter(), |d: &ast::InstBinding| d.ud());
                for bs in grouped.values() {
                    let sf = self.push();
                    for b in bs.iter() {
                        self.inst_binding(b, u);
                    }
                    self.pop(sf, bs.span());
                }
                self.pop(sf, bindings.span());
            }
            ast::Decl::Derive(_, head) => {
                // Record which types are derived for; their constructors must stay imported even
                // if never named syntactically. (PAY-3260)
                for t in head.2.iter() {
                    collect_typ_constructors(t, &mut self.derived_types);
                }
                let sf = self.push();
                let _u = self.inst_head(head);
                self.pop(sf, head.span());
            }
            ast::Decl::Foreign(_, t) => {
                let sf = self.push();
                self.typ(t);
                self.pop(sf, t.span());
            }
            ast::Decl::ForeignData(_, _) => {}
            ast::Decl::Role(d, _) => {
                self.resolve(Type, None, d.0);
            }
            ast::Decl::Fixity(_, _, e, o) => {
                self.expr(e);
                let target = match e {
                    ast::Expr::Ident(q) => self.resolved_at(q.1 .0 .1),
                    ast::Expr::Constructor(q) => self.resolved_at(q.1 .0 .1),
                    _ => None,
                };
                if let Some(target) = target {
                    let op = Name(Term, self.me, o.0 .0, Visibility::Public);
                    self.operator_aliases.insert(op, target);
                }
            }
            ast::Decl::FixityTyp(_, _, t, o) => {
                let sf = self.push();
                self.typ(t);
                self.pop(sf, t.span());
                let target = match t {
                    ast::Typ::Constructor(q) => self.resolved_at(q.1 .0 .1),
                    _ => None,
                };
                if let Some(target) = target {
                    let op = Name(Type, self.me, o.0 .0, Visibility::Public);
                    self.operator_aliases.insert(op, target);
                }
            }
            ast::Decl::Sig(_, t) => {
                // This is handled accross definitions since signatures need to have their
                // types available in the expression body.
                // let sf = self.push();
                self.typ(t);
                // self.pop(sf);
            }
            ast::Decl::Def(_, bs, e) => {
                let sf = self.push();
                for b in bs.iter() {
                    self.binder(b);
                }
                self.guarded_expr(e);
                self.pop(sf, e.span());
            }
        }
    }

    #[instrument(level = "trace", skip(self, a))]
    fn inst_head(&mut self, a @ ast::InstHead(cs, d, ts): &ast::InstHead) -> Option<Name> {
        for t in ts.iter() {
            self.typ_define_vars(t);
        }
        for ast::Constraint(_, ts) in cs.iter().flat_map(|c| c.iter()) {
            for t in ts.iter() {
                self.typ_define_vars(t);
            }
        }
        let sf = self.push();
        for t in ts.iter() {
            self.typ(t);
        }
        self.pop(sf, a.span());
        for c in cs.iter().flat_map(|c| c.iter()) {
            self.constraint(c);
        }
        self.resolveq(Class, d.0, d.1 .0)
    }

    #[instrument(level = "trace", skip(self, b))]
    fn inst_binding(&mut self, b: &ast::InstBinding, u: Option<Name>) {
        // TODO: Check if these names actually are exported from whence they came
        let l = match b {
            ast::InstBinding::Sig(l, t) => {
                self.typ(t);
                l
            }
            ast::InstBinding::Def(l, binders, e) => {
                let sf = self.push();
                for b in binders.iter() {
                    self.binder(b);
                }
                self.guarded_expr(e);
                self.pop(sf, b.span());
                l
            }
        };
        if let Some(n) = u {
            let span = l.0 .1;
            let name = Name(Term, n.module(), l.0 .0, Visibility::Public);
            self.add_usage(name, span, Sort::Ref);
        }
    }

    #[instrument(level = "trace", skip(self, e))]
    fn guarded_expr(&mut self, e: &ast::GuardedExpr) {
        match e {
            ast::GuardedExpr::Unconditional(e) => self.expr(e),
            ast::GuardedExpr::Guarded(es) => {
                for (gs, e) in es.iter() {
                    let sf = self.push();
                    for g in gs {
                        match g {
                            ast::Guard::Expr(e) => self.expr(e),
                            ast::Guard::Binder(b, e) => {
                                // NOTE[et]: We define things from the expression, so the flow of
                                // execution is different here.
                                self.expr(e);
                                self.binder(b);
                            }
                        }
                    }
                    self.expr(e);
                    self.pop(sf, e.span());
                }
            }
        }
    }

    #[instrument(level = "trace", skip(self, e))]
    fn expr(&mut self, e: &ast::Expr) {
        match e {
            ast::Expr::Typed(e, t) => {
                let sf = self.push();
                self.typ(t);
                self.expr(e);
                self.pop(sf, e.span());
            }
            ast::Expr::Op(a, o, b) => {
                self.expr(a);
                self.resolveq(Term, o.0, o.1 .0);
                self.expr(b);
            }
            ast::Expr::Infix(a, o, b) => {
                self.expr(a);
                self.expr(o);
                self.expr(b);
            }
            ast::Expr::Negate(e) => {
                self.expr(e);
            }
            ast::Expr::App(a, b) => {
                self.expr(a);
                self.expr(b);
            }
            ast::Expr::Vta(e, t) => {
                self.expr(e);
                let sf = self.push();
                self.typ(t);
                self.pop(sf, t.span());
            }
            ast::Expr::IfThenElse(_, a, tru, fal) => {
                self.expr(a);
                self.expr(tru);
                self.expr(fal);
            }
            ast::Expr::Do(qual, kw, stmts) => {
                if let Some(qual) = qual {
                    self.resolve(Namespace, None, qual.0);
                }
                for name in ["bind", "discard"] {
                    self.use_desugared(qual.map(|q| q.0 .0), name, *kw);
                }
                let sf = self.push();
                for s in stmts.iter() {
                    match s {
                        ast::DoStmt::Stmt(Some(b), e) => {
                            // NOTE[et]: We define things from the expression, so the flow of
                            // execution is different here.
                            self.expr(e);
                            self.binder(b);
                        }
                        ast::DoStmt::Stmt(None, e) => {
                            self.expr(e);
                        }
                        ast::DoStmt::Let(_, ls) => {
                            self.let_binders(ls);
                        }
                    }
                }
                self.pop(sf, stmts.span());
            }
            ast::Expr::Ado(qual, kw, stmts, ret) => {
                if let Some(qual) = qual {
                    self.resolve(Namespace, None, qual.0);
                }
                for name in ["apply", "map", "pure"] {
                    self.use_desugared(qual.map(|q| q.0 .0), name, *kw);
                }
                let sf = self.push();
                // NOTE[et]: We define things from the expression, so the flow of
                // execution is different here.
                for s in stmts.iter() {
                    match s {
                        ast::DoStmt::Stmt(_, e) => {
                            self.expr(e);
                        }
                        ast::DoStmt::Let(_, _) => {}
                    }
                }
                for s in stmts.iter() {
                    match s {
                        ast::DoStmt::Stmt(Some(b), _) => {
                            self.binder(b);
                        }
                        ast::DoStmt::Stmt(None, _) => {}
                        ast::DoStmt::Let(_, ls) => {
                            self.let_binders(ls);
                        }
                    }
                }
                self.expr(ret);
                self.pop(sf, ret.span());
            }
            ast::Expr::Lambda(_, bs, e) => {
                let sf = self.push();
                for b in bs.iter() {
                    self.binder(b);
                }
                self.expr(e);
                self.pop(sf, e.span());
            }
            ast::Expr::Where(_, e, ls) | ast::Expr::Let(_, ls, e) => {
                let sf = self.push();
                self.let_binders(ls);
                self.expr(e);
                self.pop(sf, e.span());
            }
            ast::Expr::Case(_, es, cs) => {
                for e in es.iter() {
                    self.expr(e);
                }
                for ast::CaseBranch(bs, e) in cs.iter() {
                    let sf = self.push();
                    for b in bs.iter() {
                        self.binder(b);
                    }
                    self.guarded_expr(e);
                    self.pop(sf, e.span());
                }
            }
            ast::Expr::Array(_, es, _) => {
                for e in es.iter() {
                    self.expr(e);
                }
            }
            ast::Expr::Record(_, rs, _) => {
                for r in rs {
                    match r {
                        ast::RecordLabelExpr::Pun(l) => {
                            self.label(ast::Label(l.0));
                            self.resolve(Term, None, l.0);
                        }
                        ast::RecordLabelExpr::Field(l, e) => {
                            self.label(*l);
                            self.expr(e);
                        }
                    }
                }
            }
            ast::Expr::Update(e, _, rs, _) => {
                self.expr(e);
                for r in rs.iter() {
                    self.record_update(r);
                }
            }
            ast::Expr::Access(e, ls) => {
                self.expr(e);
                for l in ls.iter() {
                    self.label(*l);
                }
            }
            ast::Expr::Section(_) => (),
            ast::Expr::Hole(_) => (),
            ast::Expr::Ident(v) => {
                self.resolveq(Term, v.0, v.1 .0);
            }
            ast::Expr::Constructor(v) => {
                self.resolveq(Term, v.0, v.1 .0);
            }
            ast::Expr::Symbol(v) => {
                self.resolveq(Term, v.0, v.1 .0);
            }
            ast::Expr::Boolean(_) => (),
            ast::Expr::Char(_) => (),
            ast::Expr::Str(_) => (),
            ast::Expr::Number(_) => (),
            ast::Expr::HexInt(_) => (),
            ast::Expr::Paren(_, e, _) => {
                self.expr(e);
            }
            ast::Expr::Error(_) => {}
        }
    }

    #[instrument(level = "trace", skip(self, r))]
    fn record_update(&mut self, r: &ast::RecordUpdate) {
        match r {
            ast::RecordUpdate::Leaf(_, e) => {
                self.expr(e);
            }
            ast::RecordUpdate::Branch(_, rs) => {
                for r in rs.iter() {
                    self.record_update(r);
                }
            }
        }
    }

    #[instrument(level = "trace", skip(self, ls))]
    fn let_binders(&mut self, ls: &[ast::LetBinding]) {
        let grouped = group_by(ls.iter(), |d: &ast::LetBinding| d.ud());
        for vs in grouped.values() {
            for v in vs {
                match v {
                    ast::LetBinding::Sig(l, _) => {
                        self.def_local(Term, l.0 .0, l.0 .1, l.0 .1);
                        break;
                    }
                    ast::LetBinding::Name(l, _, _) => {
                        self.def_local(Term, l.0 .0, l.0 .1, l.0 .1);
                        break;
                    }
                    ast::LetBinding::Pattern(_, _) => {}
                }
            }
        }
        for v in grouped.get(&None).iter().copied().flatten() {
            match v {
                ast::LetBinding::Sig(..) | ast::LetBinding::Name(..) => {
                    unreachable!()
                }
                ast::LetBinding::Pattern(b, e) => {
                    self.expr(e);
                    self.binder(b);
                }
            }
        }
        for (k, vs) in grouped.iter() {
            if k.is_none() {
                continue;
            }
            for (i, v) in vs.iter().enumerate() {
                match v {
                    ast::LetBinding::Sig(name, t) => {
                        if i != 0 {
                            self.resolve(Term, None, name.0);
                        }
                        self.typ(t);
                    }
                    ast::LetBinding::Name(name, bs, e) => {
                        if i != 0 {
                            self.resolve(Term, None, name.0);
                        }
                        let sf = self.push();
                        for b in bs.iter() {
                            self.binder(b);
                        }
                        self.guarded_expr(e);
                        self.pop(sf, e.span());
                    }
                    ast::LetBinding::Pattern(_, _) => {}
                }
            }
        }
    }

    #[instrument(level = "trace", skip(self, b))]
    fn binder(&mut self, b: &ast::Binder) {
        match b {
            ast::Binder::Typed(b, t) => {
                // let sf = self.push();
                self.typ(t);
                self.binder(b);
                // TODO: This is incorrect - it should only pop the pushed types.
                // self.pop(sf);
            }
            ast::Binder::App(a, b) => {
                self.binder(a);
                self.binder(b);
            }
            ast::Binder::Op(a, o, b) => {
                self.binder(a);
                self.resolveq(Term, o.0, o.1 .0);
                self.binder(b);
            }
            ast::Binder::Wildcard(_) => (),
            ast::Binder::Var(name) => {
                self.def_local(Term, name.0 .0, name.0 .1, name.0 .1);
            }
            ast::Binder::Named(name, b) => {
                self.def_local(Term, name.0 .0, name.0 .1, name.0 .1);
                self.binder(b);
            }
            ast::Binder::Constructor(c) => {
                self.resolveq(Term, c.0, c.1 .0);
            }
            ast::Binder::Boolean(_) => (),
            ast::Binder::Char(_) => (),
            ast::Binder::Str(_) => (),
            ast::Binder::Number(_, _) => (),
            ast::Binder::Array(_, ts, _) => {
                for b in ts.iter() {
                    self.binder(b);
                }
            }
            ast::Binder::Record(_, bs, _) => {
                for b in bs.iter() {
                    match b {
                        ast::RecordLabelBinder::Pun(l) => {
                            self.label(ast::Label(l.0));
                            self.def_local(Term, l.0 .0, l.0 .1, l.0 .1);
                        }
                        ast::RecordLabelBinder::Field(l, b) => {
                            self.label(*l);
                            self.binder(b);
                        }
                    }
                }
            }
            ast::Binder::Paren(_, b, _) => {
                self.binder(b);
            }
        }
    }

    #[instrument(level = "trace", skip(self, ts))]
    fn constraint(&mut self, ast::Constraint(c, ts): &ast::Constraint) {
        self.resolveq(Class, c.0, c.1 .0);
        for t in ts.iter() {
            self.typ(t);
        }
    }

    #[instrument(level = "trace", skip(self, t))]
    fn typ_define_vars(&mut self, t: &ast::Typ) {
        match t {
            ast::Typ::Wildcard(_)
            | ast::Typ::Constructor(_)
            | ast::Typ::Symbol(_)
            | ast::Typ::Int(_, _)
            | ast::Typ::Hole(_) => (),

            ast::Typ::Str(l) => {
                self.label(ast::Label(l.0));
            }

            ast::Typ::Var(v) => {
                if self.find_local(Type, v.0 .0).is_none() {
                    self.def_local(Type, v.0 .0, v.0 .1, v.0 .1);
                } else {
                    self.resolve(Type, None, v.0);
                }
            }
            ast::Typ::Record(rs) | ast::Typ::Row(rs) => {
                let rs = &rs.0;
                for (f, t) in rs.0.iter() {
                    self.label(*f);
                    self.typ_define_vars(t);
                }
                if let Some(t) = &rs.1 {
                    self.typ_define_vars(t);
                }
            }
            ast::Typ::Forall(xs, t) => {
                let sf = self.push();
                self.typ_var_bindings(xs);
                self.typ_define_vars(t);
                self.pop(sf, t.span());
            }
            ast::Typ::Kinded(t, _) => {
                self.typ_define_vars(t);
            }
            ast::Typ::Arr(a, b) => {
                self.typ_define_vars(a);
                self.typ_define_vars(b);
            }
            ast::Typ::Op(a, _, b) => {
                self.typ_define_vars(a);
                self.typ_define_vars(b);
            }
            ast::Typ::Constrained(_, t) => {
                self.typ_define_vars(t);
            }
            ast::Typ::App(a, b) => {
                self.typ_define_vars(a);
                self.typ_define_vars(b);
            }
            ast::Typ::Paren(_, a, _) => {
                self.typ_define_vars(a);
            }
            ast::Typ::Error(_) => (),
        }
    }

    #[instrument(level = "trace", skip(self, t))]
    fn typ(&mut self, t: &ast::Typ) {
        match t {
            ast::Typ::Wildcard(_) => (),
            ast::Typ::Var(v) => {
                self.resolve(Type, None, v.0);
            }
            ast::Typ::Constructor(v) => {
                self.resolveq(Type, v.0, v.1 .0);
            }
            ast::Typ::Symbol(v) => {
                self.resolveq(Type, v.0, v.1 .0);
            }
            ast::Typ::Str(l) => {
                self.label(ast::Label(l.0));
            }
            ast::Typ::Int(_, _) => (),
            ast::Typ::Hole(_) => (),
            ast::Typ::Record(rs) | ast::Typ::Row(rs) => {
                let rs = &rs.0;
                for (f, t) in rs.0.iter() {
                    self.label(*f);
                    self.typ(t);
                }
                if let Some(t) = &rs.1 {
                    self.typ(t);
                }
            }
            ast::Typ::Forall(xs, t) => {
                // Has to be handled by caller
                // let sf = self.push();
                for x in xs.iter() {
                    self.def_local(Type, x.0 .0 .0, x.0 .0 .1, x.0 .0 .1);
                }
                self.typ(t);
                // self.pop(sf);
            }
            ast::Typ::Kinded(t, k) => {
                // Not doing Kinds for now
                self.typ(t);

                let sf = self.push();
                self.typ(k);
                self.pop(sf, k.span());
            }
            ast::Typ::Arr(a, b) => {
                self.typ(a);
                self.typ(b);
            }
            ast::Typ::Op(a, o, b) => {
                self.typ(a);
                self.resolveq(Type, o.0, o.1 .0);
                self.typ(b);
            }
            ast::Typ::Constrained(c, t) => {
                self.constraint(c);
                self.typ(t);
            }
            ast::Typ::App(a, b) => {
                self.typ(a);
                self.typ(b);
            }
            ast::Typ::Paren(_, a, _) => {
                self.typ(a);
            }
            ast::Typ::Error(_) => {}
        }
    }

    #[instrument(level = "trace", skip(self, xs))]
    fn typ_var_bindings(&mut self, xs: &[ast::TypVarBinding]) {
        for ast::TypVarBinding(x, k, _) in xs {
            self.def_local(Type, x.0 .0, x.0 .1, x.0 .1);
            if let Some(k) = k {
                self.typ(k);
            }
        }
    }

    #[instrument(level = "trace", skip(self, f))]
    fn label(&mut self, f: ast::Label) {
        self.add_usage(
            Name(Scope::Label, ast::Ud::zero(), f.0 .0, Visibility::Public),
            f.0 .1,
            Sort::Ref,
        )
    }

    fn check_names_for_unused(&mut self) {
        for (def, spans) in self.defines.iter() {
            // NOTE[et]: This is strange...
            if def.name().starts_with_underscore()
                // Not really satisfied...
                || (def.name().is_proper() && def.scope() == Scope::Term)
                || (!def.name().is_proper() && def.scope() == Scope::Type)
                || def.scope() == Scope::Module
                || self.is_used(def)
            {
                continue;
            }

            if let Some(cons) = self.constructors.get(def) {
                let mut all_unused = true;
                for c in cons.iter() {
                    if self.is_used(c) {
                        all_unused = false;
                    } else {
                        let s = self.defines.get(c).map(|x| x.name).unwrap_or(spans.name);
                        self.errors.push(NRerrors::UnusedConstructor(*c, s));
                    }
                }
                if !all_unused {
                    continue;
                }
            }
            self.errors
                .push(NRerrors::UnusedDefinition(*def, spans.clone()));
        }
    }
}

// Build a map of all source positions that have a name connected with them. We can then use
// that mapping to update the global mapping.
pub fn resolve_names(n: &mut N, prim: ast::Ud, m: &ast::Module) -> Option<ast::Ud> {
    // You still get syntax errors - but without a module-header we can't verify the names in
    // the module. This is annoying and could possibly be fixed.
    if let Some(h) = m.0.as_ref() {
        let name = h.0 .0 .0;
        n.me = name;
        n.exports
            .push(Export::Just(Name(Module, name, name, Visibility::Public)));
        n.def_global(Module, h.0 .0 .0, h.0 .0 .1, h.0 .0 .1, true);
        // Inject the Prim import
        n.import(&ast::ImportDecl {
            start: ast::Span::Zero,
            from: ast::MName(ast::S(prim, ast::Span::Zero)),
            hiding: Vec::new(),
            names: None,
            to: None,
            end: ast::Span::Zero,
        });
        for i in h.2.iter() {
            n.import(i);
        }
        let grouped = group_by(m.1.iter(), |d: &ast::Decl| d.ud());
        for ds in grouped.values() {
            let mut is_redecl = false;
            for d in ds.iter() {
                n.decl_first(d, is_redecl);
                is_redecl = true;
            }
        }
        for ds in grouped.values() {
            let sf = n.push();
            for d in ds.iter() {
                n.decl_body(d);
            }
            n.pop(sf, ds.span());
        }

        if let Some(exports) = &h.1 {
            for ex in exports.iter() {
                n.export(ex);
            }
        } else {
            n.export_self();
        }
        for i in h.2.iter() {
            n.check_imports(i);
        }
        if !n.self_is_exported {
            n.check_names_for_unused();
        }

        Some(h.0 .0 .0)
    } else {
        None
    }
}

// Collect the type constructor Uds mentioned in a type (used to find the types named in a
// `derive` head). Over-approximates by gathering every constructor it can see. (PAY-3260)
fn collect_typ_constructors(t: &ast::Typ, out: &mut BTreeSet<ast::Ud>) {
    match t {
        ast::Typ::Constructor(q) => {
            out.insert(q.1 .0 .0);
        }
        ast::Typ::App(a, b) | ast::Typ::Arr(a, b) | ast::Typ::Kinded(a, b) => {
            collect_typ_constructors(a, out);
            collect_typ_constructors(b, out);
        }
        ast::Typ::Op(a, _, b) => {
            collect_typ_constructors(a, out);
            collect_typ_constructors(b, out);
        }
        ast::Typ::Paren(_, a, _) | ast::Typ::Forall(_, a) | ast::Typ::Constrained(_, a) => {
            collect_typ_constructors(a, out)
        }
        _ => {}
    }
}

fn group_by<'s, K, V>(
    iter: std::slice::Iter<'s, V>,
    key: impl Fn(&'s V) -> K,
) -> BTreeMap<K, Vec<&'s V>>
where
    K: Ord,
{
    let mut out = BTreeMap::new();
    for i in iter {
        out.entry(key(i)).or_insert(Vec::new()).push(i);
    }
    out
}
