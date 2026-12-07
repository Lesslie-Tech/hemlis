#![allow(unused)]

use std::{
    hash::{DefaultHasher, Hash, Hasher},
    io::Write,
};

#[derive(
    Debug, PartialEq, Eq, PartialOrd, Ord, Clone, Copy, Hash, serde::Deserialize, serde::Serialize,
)]
pub struct Fi(pub usize);

/// A range in a file. Every AST node and every stored reference carries one, so it is kept small:
/// line and column are `u32` (a document can't have 2^32 lines) and `Zero` is `fi == usize::MAX`
/// instead of a tag. Field order makes the derived ordering match the old `Known | Zero` enum:
/// by file, then start, then end, with `Zero` last.
#[derive(PartialEq, Eq, PartialOrd, Ord, Clone, Copy, Hash, serde::Deserialize, serde::Serialize)]
#[serde(from = "SpanRepr", into = "SpanRepr")]
pub struct Span {
    fi: usize,
    lo: (u32, u32),
    hi: (u32, u32),
}

#[derive(Debug, serde::Deserialize, serde::Serialize)]
enum SpanRepr {
    Known(Fi, (usize, usize), (usize, usize)),
    Zero,
}

impl From<Span> for SpanRepr {
    fn from(s: Span) -> Self {
        match s.parts() {
            Some((fi, lo, hi)) => SpanRepr::Known(fi, lo, hi),
            None => SpanRepr::Zero,
        }
    }
}

impl From<SpanRepr> for Span {
    fn from(r: SpanRepr) -> Self {
        match r {
            SpanRepr::Known(fi, lo, hi) => Span::known(fi, lo, hi),
            SpanRepr::Zero => Span::Zero,
        }
    }
}

// Prints like the enum it replaced, so tree dumps and test snapshots are unchanged.
impl std::fmt::Debug for Span {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        SpanRepr::from(*self).fmt(f)
    }
}

pub type Pos = (usize, usize);

fn narrow((l, c): Pos) -> (u32, u32) {
    (
        u32::try_from(l).unwrap_or(u32::MAX),
        u32::try_from(c).unwrap_or(u32::MAX),
    )
}

fn widen((l, c): (u32, u32)) -> Pos {
    (l as usize, c as usize)
}

impl Span {
    #[allow(non_upper_case_globals)]
    pub const Zero: Span = Span {
        fi: usize::MAX,
        lo: (0, 0),
        hi: (0, 0),
    };

    pub fn known(fi: Fi, lo: Pos, hi: Pos) -> Self {
        debug_assert!(fi.0 != usize::MAX);
        Span {
            fi: fi.0,
            lo: narrow(lo),
            hi: narrow(hi),
        }
    }

    /// The file and the start and end of a span that has a location.
    pub fn parts(&self) -> Option<(Fi, Pos, Pos)> {
        (self.fi != usize::MAX).then(|| (Fi(self.fi), widen(self.lo), widen(self.hi)))
    }

    pub fn zero() -> Self {
        Span::Zero
    }

    pub fn contains(self, (l, c): Pos) -> bool {
        self.contains_(l, c)
    }

    pub fn contains_(self, l: usize, c: usize) -> bool {
        self.lo() <= (l, c) && (l, c) < self.hi()
    }

    pub fn merge(self, other: Self) -> Self {
        match (self.parts(), other.parts()) {
            (Some((a_fi, a_lo, a_hi)), Some((b_fi, b_lo, b_hi))) => {
                assert_eq!(a_fi, b_fi);
                Span::known(a_fi, a_lo.min(b_lo), a_hi.max(b_hi))
            }
            (Some(_), None) => self,
            (None, Some(_)) => other,
            _ => self,
        }
    }

    pub fn fi(&self) -> Option<Fi> {
        self.parts().map(|(fi, ..)| fi)
    }

    pub fn lo(&self) -> Pos {
        widen(self.lo)
    }

    pub fn hi(&self) -> Pos {
        widen(self.hi)
    }

    /// The start as stored, for keys that want the compact form too.
    pub fn lo_compact(&self) -> (u32, u32) {
        self.lo
    }

    pub fn and_one_more_char(self) -> Self {
        match self.parts() {
            Some((fi, lo, hi)) => Span::known(fi, lo, (hi.0, hi.1 + 1)),
            None => Span::Zero,
        }
    }

    pub fn next_line(self) -> Self {
        match self.parts() {
            Some((fi, _, hi)) => Span::known(fi, (hi.0 + 1, 0), (hi.0 + 1, 99999)),
            None => Span::Zero,
        }
    }

    pub fn entire_line(&self) -> Self {
        match self.parts() {
            Some((fi, lo, hi)) => Span::known(fi, (lo.0, 0), (hi.0, hi.1 + 99999)),
            None => *self,
        }
    }

    pub fn right_before(&self) -> Self {
        match self.parts() {
            Some((fi, lo, _)) => Span::known(fi, lo, lo),
            None => Span::Zero,
        }
    }

    pub fn line_range(&self) -> usize {
        let (lo, hi) = self.lines();
        hi - lo + 1
    }

    pub fn area(&self) -> usize {
        let (ll, lc) = self.lo();
        let (hl, hc) = self.hi();
        fn abs_diff(a: usize, b: usize) -> usize {
            a.max(b) - a.min(b)
        }
        (abs_diff(ll, hl) + 1) * (abs_diff(lc, hc) + 1)
    }

    pub fn from_to(lo: Span, hi: Span) -> Span {
        assert!(lo.fi() == hi.fi() && hi.fi().is_some());
        Span::known(lo.fi().unwrap(), lo.lo(), hi.hi())
    }

    pub fn lines(&self) -> (usize, usize) {
        (self.lo().0, self.hi().0)
    }

    pub fn trim_end(&self) -> Span {
        match self.parts() {
            Some((fi, lo, hi)) => Span::known(fi, lo, (hi.0, hi.1 - 1)),
            None => Span::Zero,
        }
    }
}

// NOTE: I've assumed we don't have hash-collisions - given that a hit has a ~2^64 chance of
// happening - I judge we're more likely to be hindered by the limit on 2^32 lines in a
// document before we start to see collisions.
// Since most of the strings are small - we are close to optimal if it is cryptographically
// strong and follows the `Avalance Effect`.
// https://www.geeksforgeeks.org/avalanche-effect-in-cryptography/
#[derive(
    Debug, PartialEq, Eq, PartialOrd, Ord, Clone, Copy, Hash, serde::Deserialize, serde::Serialize,
)]
pub struct Ud(pub usize, pub char);

impl Ud {
    pub fn new(s: &str) -> Ud {
        let mut hasher = DefaultHasher::new();
        s.hash(&mut hasher);
        Ud(hasher.finish() as usize, s.chars().next().unwrap_or('?'))
    }

    pub fn zero() -> Self {
        Self::new("")
    }

    pub fn starts_with(&self, c: char) -> bool {
        self.1 == c
    }

    pub fn is_proper(&self) -> bool {
        self.1.is_ascii_uppercase()
    }

    pub fn starts_with_underscore(&self) -> bool {
        self.starts_with('_')
    }
}

pub trait Ast {
    fn show(&self, indent: usize, w: &mut impl Write) -> ::std::io::Result<()>;

    fn span(&self) -> Span;
}

macro_rules! ast {
    ($t:ty) => {
        impl Ast for $t {
            fn show(&self, _: usize, _: &mut impl Write) -> ::std::io::Result<()> {
                Ok(())
            }

            fn span(&self) -> Span {
                Span::zero()
            }
        }
    };
}

ast!(str);
ast!(&str);
ast!(bool);
ast!(i32);
ast!(i64);

impl Ast for Span {
    fn show(&self, indent: usize, w: &mut impl Write) -> ::std::io::Result<()> {
        writeln!(
            w,
            "{:indent$}{:?}->{:?}",
            "",
            self.lo(),
            self.hi(),
            indent = indent
        )
    }

    fn span(&self) -> Span {
        *self
    }
}

impl Ast for Ud {
    fn show(&self, _indent: usize, _w: &mut impl Write) -> ::std::io::Result<()> {
        Ok(())
    }

    fn span(&self) -> Span {
        Span::Zero
    }
}

impl<T> Ast for S<T>
where
    T: Ast,
{
    fn show(&self, indent: usize, w: &mut impl Write) -> ::std::io::Result<()> {
        self.1.show(indent, w)?;
        self.0.show(indent + 1, w)
    }

    fn span(&self) -> Span {
        self.1
    }
}

impl<T> Ast for &Vec<&T>
where
    T: Ast,
{
    fn show(&self, indent: usize, w: &mut impl Write) -> ::std::io::Result<()> {
        for i in self.iter() {
            i.show(indent + 1, w)?;
        }
        Ok(())
    }

    fn span(&self) -> Span {
        self.iter().fold(Span::zero(), |a, b| a.merge(b.span()))
    }
}

impl<T> Ast for Vec<T>
where
    T: Ast,
{
    fn show(&self, indent: usize, w: &mut impl Write) -> ::std::io::Result<()> {
        for i in self.iter() {
            i.show(indent + 1, w)?;
        }
        Ok(())
    }

    fn span(&self) -> Span {
        self.iter().fold(Span::zero(), |a, b| a.merge(b.span()))
    }
}

impl<A, B> Ast for (A, B)
where
    A: Ast,
    B: Ast,
{
    fn show(&self, indent: usize, w: &mut impl Write) -> ::std::io::Result<()> {
        writeln!(w, "{:indent$}(", "", indent = indent)?;
        self.0.show(indent + 1, w)?;
        self.1.show(indent + 1, w)?;
        writeln!(w, "{:indent$})", "", indent = indent)
    }

    fn span(&self) -> Span {
        self.0.span().merge(self.1.span())
    }
}

impl<A, B> Ast for Result<A, B>
where
    A: Ast,
    B: Ast,
{
    fn show(&self, indent: usize, w: &mut impl Write) -> ::std::io::Result<()> {
        match self {
            Ok(a) => a.show(indent, w),
            Err(a) => a.show(indent, w),
        }
    }

    fn span(&self) -> Span {
        match self {
            Ok(a) => a.span(),
            Err(a) => a.span(),
        }
    }
}

impl<A> Ast for Option<A>
where
    A: Ast,
{
    fn show(&self, indent: usize, w: &mut impl Write) -> ::std::io::Result<()> {
        match self {
            Some(x) => x.show(indent, w),
            None => writeln!(w, "{:indent$}NULL", "", indent = indent),
        }
    }

    fn span(&self) -> Span {
        match self {
            Some(a) => a.span(),
            None => Span::zero(),
        }
    }
}

impl<A> Ast for Box<A>
where
    A: Ast,
{
    fn show(&self, indent: usize, w: &mut impl Write) -> ::std::io::Result<()> {
        (&**self as &A).show(indent, w)
    }

    fn span(&self) -> Span {
        (&**self as &A).span()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct S<T>(pub T, pub Span);

#[derive(hemlis_macros::Ast, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct QProperName(pub Option<Qual>, pub ProperName);
#[derive(hemlis_macros::Ast, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct QName(pub Option<Qual>, pub Name);
#[derive(hemlis_macros::Ast, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct QSymbol(pub Option<Qual>, pub Symbol);
#[derive(hemlis_macros::Ast, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct QOp(pub Option<Qual>, pub Op);

#[derive(hemlis_macros::Ast, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Qual(pub S<Ud>);

#[derive(hemlis_macros::Ast, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ProperName(pub S<Ud>);
#[derive(hemlis_macros::Ast, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Name(pub S<Ud>);
#[derive(hemlis_macros::Ast, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Hole(pub S<Ud>);
#[derive(hemlis_macros::Ast, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Symbol(pub S<Ud>);
#[derive(hemlis_macros::Ast, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Op(pub S<Ud>);

#[derive(hemlis_macros::Ast, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Str(pub S<Ud>);
#[derive(hemlis_macros::Ast, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Int(pub S<i64>);
#[derive(hemlis_macros::Ast, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Char(pub S<Ud>);
#[derive(hemlis_macros::Ast, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Number(pub S<Ud>);
#[derive(hemlis_macros::Ast, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct HexInt(pub S<Ud>);
#[derive(hemlis_macros::Ast, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Boolean(pub S<Ud>);
#[derive(hemlis_macros::Ast, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Label(pub S<Ud>);
#[derive(hemlis_macros::Ast, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct MName(pub S<Ud>);

#[derive(hemlis_macros::Ast, Clone, Debug, PartialEq, Eq, Hash)]
pub struct Header(
    pub MName,
    pub Option<Vec<Export>>,
    pub Vec<ImportDecl>,
    pub Span,
    pub Span,
    /// Export list `(`/`)` spans (`Span::zero()` if there's no export list),
    /// so the printer can detect a break right after `(` like `Typ::Record`/
    /// `Expr::Array` do.
    pub Span,
    pub Span,
);

#[derive(hemlis_macros::Ast, Clone, Debug, PartialEq, Eq, Hash)]
pub struct Module(pub Option<Header>, pub Vec<Decl>);

#[derive(hemlis_macros::Ast, Clone, Debug, PartialEq, Eq, Hash)]
pub enum DataMember {
    All(Span),
    Some(Vec<ProperName>),
}

#[derive(hemlis_macros::Ast, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Export {
    Value(Name),
    Symbol(Symbol),
    Typ(ProperName),
    TypSymbol(Symbol),
    TypDat(ProperName, DataMember),
    Class(ProperName),
    Module(MName),
}

#[derive(hemlis_macros::Ast, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Import {
    Value(Span, Name),
    Symbol(Span, Symbol),
    Typ(Span, ProperName),
    TypDat(Span, ProperName, DataMember),
    TypSymbol(Span, Symbol),
    Class(Span, ProperName),
}

#[derive(hemlis_macros::Ast, Clone, Debug, PartialEq, Eq, Hash)]
pub struct ImportDecl {
    pub start: Span,
    pub from: MName,
    pub hiding: Vec<Import>,
    pub names: Option<Vec<Import>>,
    pub to: Option<MName>,
    pub end: Span,
}

#[derive(hemlis_macros::Ast, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Decl {
    DataKind(ProperName, Typ),
    Data(ProperName, Vec<TypVarBinding>, Vec<(ProperName, Vec<Typ>)>),

    TypeKind(ProperName, Typ),
    Type(ProperName, Vec<TypVarBinding>, Typ),

    NewTypeKind(ProperName, Typ),
    NewType(ProperName, Vec<TypVarBinding>, ProperName, Typ),

    ClassKind(ProperName, Typ),
    Class(
        Option<Constraints>,
        ProperName,
        Vec<TypVarBinding>,
        Option<Vec<FunDep>>,
        Vec<ClassMember>,
    ),

    Instance(bool, InstHead, Vec<InstBinding>),
    Derive(bool, InstHead),

    Foreign(Name, Typ),
    ForeignData(ProperName, Typ),

    Role(ProperName, Vec<S<Role>>),

    Fixity(S<FixitySide>, Number, Expr, Op),
    FixityTyp(S<FixitySide>, Number, Typ, Op),

    Sig(Name, Typ),
    Def(Name, Vec<Binder>, GuardedExpr),
}
impl Decl {
    pub fn ud(&self) -> (Option<Ud>, Ud) {
        match self {
            Decl::ForeignData(proper_name, _)
            | Decl::Role(proper_name, _)
            | Decl::DataKind(proper_name, _)
            | Decl::Data(proper_name, _, _)
            | Decl::TypeKind(proper_name, _)
            | Decl::Type(proper_name, _, _)
            | Decl::NewTypeKind(proper_name, _)
            | Decl::NewType(proper_name, _, _, _)
            | Decl::ClassKind(proper_name, _)
            | Decl::Class(_, proper_name, _, _, _) => (None, proper_name.0 .0),

            Decl::Instance(_, inst_head, _) | Decl::Derive(_, inst_head) => {
                (inst_head.1 .0.map(|x| x.0 .0), inst_head.1 .1 .0 .0)
            }

            Decl::Foreign(name, _) | Decl::Sig(name, _) | Decl::Def(name, _, _) => {
                (None, name.0 .0)
            }

            Decl::Fixity(_, _, _, op) | Decl::FixityTyp(_, _, _, op) => (None, op.0 .0),
        }
    }
}

#[derive(hemlis_macros::Ast, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FixitySide {
    L,
    R,
    C,
}

#[derive(hemlis_macros::Ast, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Role {
    Nominal,
    Representational,
    Phantom,
}

#[derive(hemlis_macros::Ast, Clone, Debug, PartialEq, Eq, Hash)]
pub enum InstBinding {
    Sig(Name, Typ),
    Def(Name, Vec<Binder>, GuardedExpr),
}
impl InstBinding {
    pub fn ud(&self) -> Ud {
        match self {
            InstBinding::Sig(name, _) | InstBinding::Def(name, _, _) => name.0 .0,
        }
    }
}

#[derive(hemlis_macros::Ast, Clone, Debug, PartialEq, Eq, Hash)]
pub struct InstHead(pub Option<Constraints>, pub QProperName, pub Vec<Typ>);

#[derive(hemlis_macros::Ast, Clone, Debug, PartialEq, Eq, Hash)]
pub struct ClassMember(pub Name, pub Typ);

#[derive(hemlis_macros::Ast, Clone, Debug, PartialEq, Eq, Hash)]
pub struct Constraint(pub QProperName, pub Vec<Typ>);

/// A comma-separated `(A, B) =>`/`(A, B) <=` constraint context, or the
/// parenless single-constraint form `A =>`/`A <=` (`Span::zero()` open/close
/// marks the parenless form). Carrying the real bracket spans, rather than
/// just `Vec<Constraint>`, is what lets the printer tell whether the source
/// had this expanded across multiple lines.
#[derive(hemlis_macros::Ast, Clone, Debug, PartialEq, Eq, Hash)]
pub struct Constraints(pub Span, pub Vec<Constraint>, pub Span);

impl Constraints {
    pub fn iter(&self) -> std::slice::Iter<'_, Constraint> {
        self.1.iter()
    }
}

#[derive(hemlis_macros::Ast, Clone, Debug, PartialEq, Eq, Hash)]
pub struct FunDep(pub Vec<Name>, pub Vec<Name>);

#[derive(hemlis_macros::Ast, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Typ {
    Wildcard(Span),
    Var(Name),
    Constructor(QProperName),
    Symbol(QSymbol),
    Str(Str),
    Int(bool, Int),
    Hole(Hole),
    Record(S<Row>),
    Row(S<Row>),

    Forall(Vec<TypVarBinding>, Box<Typ>),
    Kinded(Box<Typ>, Box<Typ>),
    Arr(Box<Typ>, Box<Typ>),
    Op(Box<Typ>, QOp, Box<Typ>),
    Constrained(Constraint, Box<Typ>),
    App(Box<Typ>, Box<Typ>),
    Paren(Span, Box<Typ>, Span),

    Error(Span),
}

impl Typ {
    pub fn cast_to_constraint(self) -> Option<Constraint> {
        fn inner(a: Typ, mut args: Vec<Typ>) -> Option<Constraint> {
            match a {
                Typ::Symbol(_)
                | Typ::Str(_)
                | Typ::Int(_, _)
                | Typ::Hole(_)
                | Typ::Record(_)
                | Typ::Var(_)
                | Typ::Wildcard(_)
                | Typ::Row(_)
                | Typ::Forall(_, _)
                | Typ::Kinded(_, _)
                | Typ::Op(_, _, _)
                | Typ::Constrained(_, _)
                | Typ::Error(_)
                | Typ::Arr(_, _) => None,

                Typ::Paren(_, x, _) => inner(*x, args),

                Typ::Constructor(n) => Some(Constraint(n, args)),
                Typ::App(l, r) => {
                    args.insert(0, *r);
                    inner(*l, args)
                }
            }
        }
        inner(self, Vec::new())
    }
}

#[derive(hemlis_macros::Ast, Clone, Debug, PartialEq, Eq, Hash)]
pub struct TypVarBinding(pub Name, pub Option<Typ>, pub bool);

#[derive(hemlis_macros::Ast, Clone, Debug, PartialEq, Eq, Hash)]
pub struct Row(pub Vec<(Label, Typ)>, pub Option<Box<Typ>>);

#[derive(hemlis_macros::Ast, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Binder {
    Typed(Box<Binder>, Typ),

    App(Box<Binder>, Box<Binder>),
    // TODO
    Op(Box<Binder>, QOp, Box<Binder>),

    Wildcard(Span),
    Var(Name),
    Named(Name, Box<Binder>),
    Constructor(QProperName),
    Boolean(Boolean),
    Char(Char),
    Str(Str),
    Number(bool, Number),
    /// `[`/`]` bracket spans, needed so `.span()` doesn't collapse to
    /// `Span::Zero` for an empty `[]` (which would make `print_case_branch`'s
    /// blank-line/break calculations lose that source row entirely).
    Array(Span, Vec<Binder>, Span),
    /// Same reasoning as `Array` above, for `{`/`}` and empty `{}`.
    Record(Span, Vec<RecordLabelBinder>, Span),
    Paren(Span, Box<Binder>, Span),
}

impl Binder {
    pub fn to_constructor(bs: Vec<Binder>) -> Result<Binder, &'static str> {
        Ok(match (bs.first().cloned(), bs.len()) {
            (None, 0) => return Err("Empty binder is not allowed"),
            (Some(a), 1) => a,
            (Some(a@Binder::Constructor(_)), _) => {
                let mut out = a;
                for b in bs.into_iter().skip(1) {
                    out = Binder::App(Box::new(out), Box::new(b));
                }
                out
            }
            (_, _) => return Err("For this to be a constructor application the first binder needs to be a constructor"),
        })
    }
}

#[derive(hemlis_macros::Ast, Clone, Debug, PartialEq, Eq, Hash)]
pub enum GuardedExpr {
    Unconditional(Expr),
    Guarded(Vec<(Vec<Guard>, Expr)>),
}

#[derive(hemlis_macros::Ast, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Guard {
    Expr(Expr),
    Binder(Binder, Expr),
}

#[derive(hemlis_macros::Ast, Clone, Debug, PartialEq, Eq, Hash)]
pub enum LetBinding {
    Sig(Name, Typ),
    Name(Name, Vec<Binder>, GuardedExpr),
    Pattern(Binder, Expr),
}
impl LetBinding {
    pub fn ud(&self) -> Option<Ud> {
        match self {
            LetBinding::Sig(name, _) | LetBinding::Name(name, _, _) => Some(name.0 .0),
            LetBinding::Pattern(_, _) => None,
        }
    }
}

#[derive(hemlis_macros::Ast, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Expr {
    Typed(Box<Expr>, Typ),
    Op(Box<Expr>, QOp, Box<Expr>),
    Infix(Box<Expr>, Box<Expr>, Box<Expr>),
    Negate(Box<Expr>),
    App(Box<Expr>, Box<Expr>),
    Vta(Box<Expr>, Typ),
    IfThenElse(Span, Box<Expr>, Box<Expr>, Box<Expr>),
    Do(Option<Qual>, Span, Vec<DoStmt>),
    Ado(Option<Qual>, Span, Vec<DoStmt>, Box<Expr>),
    Lambda(Span, Vec<Binder>, Box<Expr>),
    Let(Span, Vec<LetBinding>, Box<Expr>),
    Where(Span, Box<Expr>, Vec<LetBinding>),

    Case(Span, Vec<Expr>, Vec<CaseBranch>),

    Array(Span, Vec<Expr>, Span),
    Record(Span, Vec<RecordLabelExpr>, Span),
    Update(Box<Expr>, Span, Vec<RecordUpdate>, Span),
    Access(Box<Expr>, Vec<Label>),

    Section(Span),
    Hole(Hole),
    Ident(QName),
    Constructor(QProperName),
    Symbol(QSymbol),
    Boolean(Boolean),
    Char(Char),
    Str(Str),
    Number(Number),
    HexInt(HexInt),
    Paren(Span, Box<Expr>, Span),

    Error(Span),
}

#[derive(hemlis_macros::Ast, Clone, Debug, PartialEq, Eq, Hash)]
pub enum RecordLabelExpr {
    Pun(Name),
    Field(Label, Expr),
}

#[derive(hemlis_macros::Ast, Clone, Debug, PartialEq, Eq, Hash)]
pub enum RecordLabelBinder {
    Pun(Name),
    Field(Label, Binder),
}

#[derive(hemlis_macros::Ast, Clone, Debug, PartialEq, Eq, Hash)]
pub enum RecordUpdate {
    Leaf(Label, Expr),
    Branch(Label, Vec<RecordUpdate>),
}

#[derive(hemlis_macros::Ast, Clone, Debug, PartialEq, Eq, Hash)]
pub struct CaseBranch(pub Vec<Binder>, pub GuardedExpr);

#[derive(hemlis_macros::Ast, Clone, Debug, PartialEq, Eq, Hash)]
pub enum DoStmt {
    Stmt(Option<Binder>, Box<Expr>),
    /// The `Span` is the `let` keyword's own span, so `.span()` doesn't
    /// start at the first binding (after `let`) and undercount a preceding
    /// blank-line gap on reparse of our own output.
    Let(Span, Vec<LetBinding>),
}
