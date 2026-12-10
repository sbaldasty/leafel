import Translator.Syntax

/-! Type checking, and lowering to a small core language in which every step that
could fail (a call or a division) stands on its own. -/

namespace Leafel

/-! ## Type parameters -/

/-- What some type parameters stand for. -/
abbrev Types := List (String × Ty)

partial def Ty.vars : Ty → List String
  | .int | .bool | .string => []
  | .record _ args => args.flatMap vars
  | .list t => t.vars
  | .fn a b => a.vars ++ b.vars
  | .var x => [x]

/-- Replace type parameters. -/
partial def Ty.inst (τ : Types) : Ty → Ty
  | .var x => (τ.lookup x).getD (.var x)
  | .list t => .list (t.inst τ)
  | .fn a b => .fn (a.inst τ) (b.inst τ)
  | .record r args => .record r (args.map (inst τ))
  | t => t

/-- Find out what the type parameters in `pattern` stand for if it is to be `t`. -/
partial def Ty.unify (τ : Types) (pattern t : Ty) : Option Types :=
  match pattern, t with
  | .var x, t => match τ.lookup x with
    | some u => if u == t then some τ else none
    | none => if t matches .fn .. then none else some ((x, t) :: τ)
  | .list a, .list b => unify τ a b
  | .fn a b, .fn c d => do unify (← unify τ a c) b d
  | .record r as, .record r' bs =>
    if r != r' || as.length != bs.length then none else (as.zip bs).foldlM (fun τ (a, b) => unify τ a b) τ
  | a, b => if a == b then some τ else none

/-- The records that a type mentions. -/
partial def Ty.records : Ty → List String
  | .record r args => r :: args.flatMap records
  | .list t => t.records
  | .fn a b => a.records ++ b.records
  | _ => []

/-- What a list is made of, all the way down. -/
def Ty.element : Ty → Ty
  | .list t => t.element
  | t => t

/-- Type parameters that stand for themselves. -/
def Ty.rigid (ts : List Ty) : Types := ts.flatMap fun t => t.vars.map fun x => (x, .var x)

/-- The type, if it is known by now. -/
def Ty.known (τ : Types) (t : Ty) : Option Ty :=
  if t.vars.all (τ.lookup · |>.isSome) then some (t.inst τ) else none

/-! ## Core language -/

/-- Type-checked expressions that can't fail. Contracts are made of these. -/
inductive Pure where
  | var (x : String) (ty : Ty)
  | int (value : Nat)
  | bool (value : Bool)
  | string (value : String)
  | list (elem : Ty) (elems : List Pure)
  | bin (op : Op) (a b : Pure)
  | not (a : Pure)
  | neg (a : Pure)
  | ite (c a b : Pure)
  | length (a : Pure)
  /-- A `Bool` value put in place of a variable. It is printed the way Lean sees it. -/
  | value (a : Pure)
  | quant (all : Bool) (x : String) (over : Ty ⊕ Pure) (body : Pure)
  | cases (xs ifNil : Pure) (head tail : String) (ifCons : Pure)
  /-- Some value, where it doesn't matter which: for a case that can't happen. -/
  | default (ty : Ty)
  /-- A routine as a function. Other functions are variables. -/
  | routine (f : String) (ty : Ty)
  /-- The value of a function. In contracts and laws, every routine is a function. -/
  | app (f : Pure) (result : Ty) (args : List Pure) (pos : Pos := ⟨0, 0⟩)
  | holds (predicate : String) (args : List Pure)
  /-- For all types: the type parameters of a law. -/
  | forallTypes (names : List String) (body : Pure)
  /-- A new record, with what its type parameters stand for, and its fields in the order
  they were declared. -/
  | make (record : String) (types : List Ty) (fields : List Pure)
  | field (e : Pure) (record name : String) (ty : Ty)
  /-- That a value whose type is a type parameter is valid, whatever that means for the type. -/
  | valid (e : Pure)
  deriving Inhabited, BEq

partial def Pure.ty : Pure → Ty
  | var _ t | routine _ t | default t => t
  | int _ | neg _ | length _ => .int
  | bool _ | not _ | quant .. | value _ | holds .. | forallTypes .. | valid _ => .bool
  | app _ t .. => t
  | make r ts _ => .record r ts
  | field _ _ _ t => t
  | cases _ a _ _ _ => a.ty
  | string _ => .string
  | list t _ => .list t
  | ite _ a _ => a.ty
  | bin op a b => match op with
    | .add | .sub | .mul | .div | .mod => .int
    | .append => a.ty
    | .cons => b.ty
    | _ => .bool

/-- Replace type parameters. -/
partial def Pure.instTypes (τ : Types) : Pure → Pure
  | var x t => var x (t.inst τ)
  | routine f t => routine f (t.inst τ)
  | default t => default (t.inst τ)
  | int n => int n
  | bool b => bool b
  | string s => string s
  | list t es => list (t.inst τ) (es.map (instTypes τ))
  | bin op a b => bin op (a.instTypes τ) (b.instTypes τ)
  | not a => not (a.instTypes τ)
  | neg a => neg (a.instTypes τ)
  | length a => length (a.instTypes τ)
  | value a => value (a.instTypes τ)
  | ite c a b => ite (c.instTypes τ) (a.instTypes τ) (b.instTypes τ)
  | cases xs a h t b => cases (xs.instTypes τ) (a.instTypes τ) h t (b.instTypes τ)
  | app f t args pos => app (f.instTypes τ) (t.inst τ) (args.map (instTypes τ)) pos
  | holds p args => holds p (args.map (instTypes τ))
  | forallTypes xs body => forallTypes xs (body.instTypes (τ.filter (!xs.contains ·.1)))
  | quant all x over body =>
    quant all x (match over with | .inl t => .inl (t.inst τ) | .inr xs => .inr (xs.instTypes τ)) (body.instTypes τ)
  | make r ts es => make r (ts.map (·.inst τ)) (es.map (instTypes τ))
  | field e r f t => field (e.instTypes τ) r f (t.inst τ)
  | valid e => valid (e.instTypes τ)

partial def Pure.mentions (x : String) : Pure → Bool
  | var y _ | routine y _ => x == y
  | int _ | bool _ | string _ | default _ => false
  | list _ es => es.any (mentions x)
  | bin _ a b => a.mentions x || b.mentions x
  | not a | neg a | length a | value a => a.mentions x
  | ite c a b => c.mentions x || a.mentions x || b.mentions x
  | quant _ y over body =>
    (match over with | .inl _ => false | .inr xs => xs.mentions x) || (x != y && body.mentions x)
  | cases xs a h t b => xs.mentions x || a.mentions x || (x != h && x != t && b.mentions x)
  | app f _ args _ => f.mentions x || args.any (mentions x)
  | holds _ args | make _ _ args => args.any (mentions x)
  | forallTypes _ body | field body .. | valid body => body.mentions x

/-- Does this compare values of a type that might not have a test for equality? Comparing a
list with `[]` doesn't need one. -/
def Pure.needsEquality (op : Op) (a b : Pure) : Bool :=
  match op with
  | .eq | .ne | .same | .notSame => !a.ty.vars.isEmpty && !(a matches .list _ []) && !(b matches .list _ [])
  | .mem => !a.ty.vars.isEmpty
  | _ => false

/-- Can Lean decide whether this is true? -/
partial def Pure.decidable : Pure → Bool
  | .var .. | .routine .. | .int _ | .bool _ | .string _ | .default _ => true
  | .list _ es | .app _ _ es _ | .make _ _ es => es.all decidable
  | .bin op a b => a.decidable && b.decidable && !Pure.needsEquality op a b
  | .not a | .neg a | .length a | .value a | .field a .. => a.decidable
  | .valid _ => false
  | .ite c a b => c.decidable && a.decidable && b.decidable
  | .cases xs a _ _ b => xs.decidable && a.decidable && b.decidable
  | .quant _ _ (.inl _) _ | .holds .. | .forallTypes .. => false
  | .quant _ _ (.inr xs) body => xs.decidable && body.decidable

/-- The routines that are mentioned, whether or not they are called. -/
partial def Pure.routines : Pure → List String
  | routine f _ => [f]
  | var .. | int _ | bool _ | string _ | default _ => []
  | list _ es | holds _ es | make _ _ es => es.flatMap routines
  | forallTypes _ body | field body .. | valid body => body.routines
  | app f _ args _ => f.routines ++ args.flatMap routines
  | bin _ a b => a.routines ++ b.routines
  | not a | neg a | length a | value a => a.routines
  | ite c a b => c.routines ++ a.routines ++ b.routines
  | cases xs a _ _ b => xs.routines ++ a.routines ++ b.routines
  | quant _ _ over body => (match over with | .inl _ => [] | .inr xs => xs.routines) ++ body.routines

/-- The variables that are called as functions. -/
partial def Pure.calledVars : Pure → List String
  | app f _ args _ => (match f with | var g _ => [g] | _ => []) ++ args.flatMap calledVars
  | routine .. | var .. | int _ | bool _ | string _ | default _ => []
  | list _ es | holds _ es | make _ _ es => es.flatMap calledVars
  | forallTypes _ body | field body .. | valid body => body.calledVars
  | bin _ a b => a.calledVars ++ b.calledVars
  | not a | neg a | length a | value a => a.calledVars
  | ite c a b => c.calledVars ++ a.calledVars ++ b.calledVars
  | cases xs a _ _ b => xs.calledVars ++ a.calledVars ++ b.calledVars
  | quant _ _ over body => (match over with | .inl _ => [] | .inr xs => xs.calledVars) ++ body.calledVars

/-- Does this depend on a routine, or on what a function returns? -/
def Pure.calls (p : Pure) : Bool := !p.routines.isEmpty || !p.calledVars.isEmpty

/-- Can `leafel eval` test this contract? A function it calls might fail, or never return. -/
def Pure.testable (p : Pure) : Bool := p.decidable && !p.calls

/-- Rename the routines. -/
partial def Pure.renameRoutines (ρ : String → String) : Pure → Pure
  | routine f t => routine (ρ f) t
  | app f t args pos => app (f.renameRoutines ρ) t (args.map (renameRoutines ρ)) pos
  | list t es => list t (es.map (renameRoutines ρ))
  | holds p args => holds p (args.map (renameRoutines ρ))
  | forallTypes xs body => forallTypes xs (body.renameRoutines ρ)
  | bin op a b => bin op (a.renameRoutines ρ) (b.renameRoutines ρ)
  | not a => not (a.renameRoutines ρ)
  | neg a => neg (a.renameRoutines ρ)
  | length a => length (a.renameRoutines ρ)
  | value a => value (a.renameRoutines ρ)
  | ite c a b => ite (c.renameRoutines ρ) (a.renameRoutines ρ) (b.renameRoutines ρ)
  | cases xs a h t b => cases (xs.renameRoutines ρ) (a.renameRoutines ρ) h t (b.renameRoutines ρ)
  | quant all x over body =>
    quant all x (match over with | .inl t => .inl t | .inr xs => .inr (xs.renameRoutines ρ)) (body.renameRoutines ρ)
  | make r ts es => make r ts (es.map (renameRoutines ρ))
  | field e r f t => field (e.renameRoutines ρ) r f t
  | valid e => valid (e.renameRoutines ρ)
  | e => e

/-- Replace variables, renaming bound variables that would capture. -/
partial def Pure.subst (σ : List (String × Pure)) : Pure → Pure
  | var x t => match σ.lookup x with
    | some (var y t) => var y t
    | some e => if e.ty == .bool then value e else e
    | none => var x t
  | value a => value (a.subst σ)
  | list t es => list t (es.map (subst σ))
  | bin op a b => bin op (a.subst σ) (b.subst σ)
  | not a => not (a.subst σ)
  | neg a => neg (a.subst σ)
  | length a => length (a.subst σ)
  | ite c a b => ite (c.subst σ) (a.subst σ) (b.subst σ)
  | app f t args pos => app (f.subst σ) t (args.map (subst σ)) pos
  | holds p args => holds p (args.map (subst σ))
  | forallTypes xs body => forallTypes xs (body.subst σ)
  | make r ts es => make r ts (es.map (subst σ))
  | field e r f t => field (e.subst σ) r f t
  | valid e => valid (e.subst σ)
  | cases xs a h t b =>
    let elemTy := match xs.ty with | .list t => t | t => t
    let h' := fresh [h, t] [] b h
    let t' := fresh [h, t] [h'] b t
    cases (xs.subst σ) (a.subst σ) h' t' (b.subst ((t, var t' xs.ty) :: (h, var h' elemTy) :: σ))
  | quant all x over body =>
    let elemTy := match over with
      | .inl t => t
      | .inr xs => match xs.ty with | .list t => t | t => t
    let y := fresh [x] [] body x
    let over := match over with | .inl t => .inl t | .inr xs => .inr (xs.subst σ)
    quant all y over (body.subst ((x, var y elemTy) :: σ))
  | e => e
where
  /-- A name based on `y` for a variable bound in `body`, where the variables in `bound`
  are being renamed and the names in `taken` can't be used. -/
  fresh (bound taken : List String) (body : Pure) (y : String) : String :=
    if taken.contains y || σ.any (·.2.mentions y) || (!bound.contains y && body.mentions y)
    then fresh bound taken body (y ++ "'") else y

/-- Something that must hold for a call in a contract or a law to be allowed. -/
structure Duty where
  pos : Pos
  /-- The routine called, and the clause of its `requires`. -/
  routine : String
  clause : String
  text : String
  prop : Pure
  deriving Inhabited

/-- A checked clause of a contract, or a law. `prop` includes what the clause assumes
about the values it quantifies over. -/
structure Spec where
  pos : Pos
  name : String
  text : String
  prop : Pure
  duties : List Duty := []
  deriving Inhabited

structure Signature where
  name : String
  /-- The type parameters, or at a call what they stand for. -/
  types : List Ty
  params : List (String × Ty)
  result : Ty
  requires : List Spec
  ensures : List Spec
  deriving Inhabited

/-- The type of a routine as a function. -/
def Signature.ty (sig : Signature) : Ty := sig.params.foldr (fun p t => .fn p.2 t) sig.result

def Spec.instTypes (τ : Types) (s : Spec) : Spec := { s with
  prop := s.prop.instTypes τ
  duties := s.duties.map fun d => { d with prop := d.prop.instTypes τ } }

/-- Replace type parameters. -/
def Signature.instTypes (τ : Types) (sig : Signature) : Signature := { sig with
  types := sig.types.map (·.inst τ)
  params := sig.params.map fun (x, t) => (x, t.inst τ)
  result := sig.result.inst τ
  requires := sig.requires.map (·.instTypes τ)
  ensures := sig.ensures.map (·.instTypes τ) }

/-- The names of the type parameters. -/
def Signature.typeNames (sig : Signature) : List String := sig.types.flatMap (·.vars)

structure CheckedPredicate where
  name : String
  types : List String
  params : List (String × Ty)
  body : Pure
  /-- How many routines are declared before it, and how many declarations of any kind. -/
  after : Nat := 0
  index : Nat := 0
  deriving Inhabited

/-- The parameters and the result of a function. -/
def Ty.uncurry : Ty → List Ty × Ty
  | .fn a b => let (params, result) := b.uncurry; (a :: params, result)
  | t => ([], t)

structure CheckedRecord where
  name : String
  /-- The type parameters. -/
  types : List String := []
  fields : List (String × Ty)
  /-- Statements about the fields, which are variables named after them. -/
  invariant : List Spec
  /-- How many routines are declared before it, and how many declarations of any kind. -/
  after : Nat
  index : Nat := 0
  deriving Inhabited

/-- A name based on `x` that `e` doesn't mention. -/
partial def Pure.freshFor (e : Pure) (x : String) : String :=
  if e.mentions x then e.freshFor (x ++ "'") else x

/-- Does a value of this type contain records? -/
def Ty.hasRecord : Ty → Bool
  | .record _ _ => true
  | .list t => t.hasRecord
  | .fn a b => a.hasRecord || b.hasRecord
  | _ => false

mutual

/-- What it takes for `e`, of type `t`, to be valid: every record in it satisfies its
invariant. `none` if there is nothing to it. Where the type has type parameters and no
records, this is `Pure.valid`, which leaves the meaning open. Otherwise it is written out,
in the shape that `Leafel.Valid` gives it. -/
partial def Ty.validity (recs : List CheckedRecord) (t : Ty) (e : Pure) : Option Pure :=
  -- A function is valid if its results are, and those of some types always are.
  let result := t.uncurry.2
  if result.vars.isEmpty && !result.hasRecord then none else
  if !t.hasRecord then (if t.vars.isEmpty then none else some (.valid e)) else
  match t with
  | .int | .bool | .string => none
  | .var _ => some (.valid e)
  | .list u =>
    let x := e.freshFor "x"
    (u.validity recs (.var x u)).map fun p => .quant true x (.inr e) p
  | .record r args => do
    let some rd := recs.find? (·.name == r) | none
    let τ := rd.types.zip args
    let fields := rd.fields.map fun (f, ft) => (f, Pure.field e r f (ft.inst τ))
    -- A part for each field whose declared type can be invalid, so that this has the shape
    -- that `Leafel.Valid` gives the record whatever its type parameters stand for. Where the
    -- field is of a type that is always valid, the part says so.
    let fieldParts := rd.fields.filterMap fun (f, ft) =>
      if (ft.validity recs (.var f ft)).isNone then none else
      let v := Pure.field e r f (ft.inst τ)
      some <| match (ft.inst τ).validity recs v with
        | some p => (p, false)
        | none => (if (ft.inst τ).trivialValid recs then .bool true else .valid v, true)
    let invariant := rd.invariant.map fun c => (c.prop.instTypes τ).subst fields
    if invariant.isEmpty && fieldParts.all (·.2) then none else
    let parts := fieldParts.map (·.1) ++ invariant
    parts.getLast?.map fun last => parts.dropLast.foldr (.bin .and) last
  | .fn .. =>
    let (params, result) := t.uncurry
    let xs := params.zipIdx.map fun (p, i) => (e.freshFor (["x", "y", "z"].getD i s!"x{i + 1}"), p)
    let args := xs.map fun (x, p) => Pure.var x p
    (result.validity recs (.app e result args)).map fun goal =>
      xs.foldr (init := goal) fun (x, p) b =>
        .quant true x (.inl p) (match p.validity recs (.var x p) with | some v => .bin .imp v b | none => b)

/-- Is every value of this type valid, by definition? Then `Leafel.valid` means `True` for it.
For a list or a function, it means that each element or result is valid. -/
partial def Ty.trivialValid (recs : List CheckedRecord) : Ty → Bool
  | .int | .bool | .string => true
  | .record r _ => match recs.find? (·.name == r) with
    | some rd => let t := Ty.record r (rd.types.map .var); (t.validity recs (.var "x" t)).isNone
    | none => true
  | _ => false

end

/-- Write out what can only be said once the types are known. That a value containing records
is valid becomes what their invariants say, and a predicate used at a type that contains
records is written out, so that its quantifiers say which records are valid. Other types
keep `Leafel.valid`, which means nothing for them: the generated statements must stay the same
as the generic ones, up to unfolding definitions. -/
partial def Pure.expand (recs : List CheckedRecord) (preds : List CheckedPredicate) : Pure → Pure
  | valid e =>
    let e := e.expand recs preds
    if !e.ty.hasRecord then valid e else
    match e.ty.validity recs e with
    | some p => p
    | none => if e.ty.trivialValid recs then .bool true else valid e
  | holds p args =>
    let args := args.map (expand recs preds)
    match preds.find? (·.name == p) with
    | some pd =>
      let τ := (pd.params.zip args).foldl (init := []) fun τ ((_, t), a) => (t.unify τ a.ty).getD τ
      let concrete (x : String) := match τ.lookup x with
        | some t => t.vars.isEmpty && t.hasRecord
        | none => false
      if pd.types.any concrete then
        ((pd.body.instTypes τ).subst ((pd.params.map (·.1)).zip args)).expand recs preds
      else holds p args
    | none => holds p args
  | bin op a b => bin op (a.expand recs preds) (b.expand recs preds)
  | list t es => list t (es.map (expand recs preds))
  | not a => not (a.expand recs preds)
  | neg a => neg (a.expand recs preds)
  | length a => length (a.expand recs preds)
  | value a => value (a.expand recs preds)
  | ite c a b => ite (c.expand recs preds) (a.expand recs preds) (b.expand recs preds)
  | cases xs a h t b => cases (xs.expand recs preds) (a.expand recs preds) h t (b.expand recs preds)
  | app f t args pos => app (f.expand recs preds) t (args.map (expand recs preds)) pos
  | forallTypes xs body => forallTypes xs (body.expand recs preds)
  | quant all x over body =>
    quant all x (match over with | .inl t => .inl t | .inr xs => .inr (xs.expand recs preds)) (body.expand recs preds)
  | make r ts es => make r ts (es.map (expand recs preds))
  | field e r f t => field (e.expand recs preds) r f t
  | e => e

private def Spec.expand (recs : List CheckedRecord) (preds : List CheckedPredicate) (s : Spec) : Spec := { s with
  prop := s.prop.expand recs preds
  duties := s.duties.map fun d => { d with prop := d.prop.expand recs preds } }

/-- `Signature.instTypes`, then what that makes it possible to write out. -/
def Signature.instExpand (recs : List CheckedRecord) (preds : List CheckedPredicate) (τ : Types) (sig : Signature) :
    Signature :=
  let sig := sig.instTypes τ
  { sig with requires := sig.requires.map (·.expand recs preds), ensures := sig.ensures.map (·.expand recs preds) }

inductive Callee where
  | routine (sig : Signature)
  /-- A parameter that is a function. -/
  | param (f : String) (ty result : Ty)
  | div | mod
  deriving Inhabited

inductive Core where
  | ret (pos : Pos) (value : Pure)
  /-- `let x ← f args`. -/
  | call (pos : Pos) (x : String) (f : Callee) (args : List Pure) (k : Core)
  | letIn (x : String) (value : Pure) (k : Core)
  | assert (p : Spec) (k : Core)
  | ite (c : Pure) (a b : Core)
  | cases (xs : Pure) (ifNil : Core) (head tail : String) (ifCons : Core)
  /-- A case that was left out of the `match` at `pos`, because it can't happen. -/
  | omitted (pos : Pos) (isNil : Bool) (ty : Ty)
  /-- `let x ← m`, where `m` branches. -/
  | join (x : String) (ty : Ty) (m k : Core)
  /-- `let x := R { ... }`, which has to satisfy the invariant of `R`. `types` are what the
  type parameters of `R` stand for. -/
  | make (pos : Pos) (x : String) (record : String) (types : List Ty) (fields : List Pure) (k : Core)
  deriving Inhabited

structure CheckedRoutine where
  sig : Signature
  pos : Pos
  recursive : Bool
  /-- Closed statements about this routine and earlier ones, as functions. -/
  laws : List Spec
  body : Core
  deriving Inhabited

structure CheckedFile where
  predicates : List CheckedPredicate := []
  routines : List CheckedRoutine := []
  records : List CheckedRecord := []

/-! ## The checker -/

private structure State where
  sigs : List Signature
  predicates : List CheckedPredicate := []
  records : List CheckedRecord := []
  module : String
  /-- The routine being checked. -/
  self : String := ""
  used : List String := []
  /-- Names of the `ensures`, `satisfies` and `assert` clauses so far. Each names a theorem. -/
  clauses : List String := []

private abbrev M := StateT State (Except SourceError)

/-- Variables in scope, by source name. -/
private abbrev Env := List (String × Pure)

private def err {α : Type} (pos : Pos) (message : String) : M α := throw ⟨pos, message⟩

/-- Words that can't be names: Lean's keywords, and names the generated code
relies on. If a Lean keyword is missing here, the generated files won't compile. -/
private def reserved : List String := "abbrev at attribute axiom bif break by calc catch class coinductive continue def deriving do \
   elab end example export extends finally for from fun generalizing have hiding idbg import \
   include inductive infix infixl infixr initialize instance local macro matches meta module mut \
   mutual namespace nofun nomatch noncomputable nonrec notation omit opaque open partial \
   partial_fixpoint postfix prefix private protected public recall renaming repeat reprove return \
   scoped seal section set_option show simproc sorry structure suffices syntax termination_by \
   decreasing_by theorem try universe unless unsafe unseal until using variable where while check \
   decide div length measure mod pure result".splitOn " "

private def checkName (pos : Pos) (x : String) : M Unit := do
  if reserved.contains x then err pos s!"`{x}` is reserved: choose another name"
  if x.front.isUpper then err pos s!"`{x}` must start with a lowercase letter"
  if x.front == '_' then err pos s!"`{x}` must start with a letter"

/-- Names that Lean or the generated files give to facts about a routine. -/
private def isTakenByLean (x : String) : Bool :=
  ["proof", "sound", "lawful", "terminates", "eq_def", "eq_unfold", "congr_simp", "induct", "induct_unfolding", "mutual_induct",
   "fixpoint_induct", "partial_correctness", "fun_cases", "fun_cases_unfolding"].contains x ||
  ["eq_", "hcongr_", "match_"].any fun p =>
    x.startsWith p && x.length > p.length && (x.drop p.length).all Char.isDigit

private def checkClauseName (c : Clause) (others : List String) : M Unit := do
  checkName c.pos c.name
  if isTakenByLean c.name then err c.pos s!"`{c.name}` is reserved: choose another name"
  if others.contains c.name then err c.pos s!"there is already a clause named `{c.name}`"

/-- A name based on `x` that nothing else in the routine uses. -/
private def fresh (x : String) : M String := do
  let x := if x == "_" then "_unused" else x
  let used := (← get).used
  let rec go (fuel i : Nat) : String :=
    let y := s!"{x}_{i}"
    match fuel with
    | 0 => y
    | fuel + 1 => if used.contains y then go fuel (i + 1) else y
  let y := if used.contains x then go used.length 2 else x
  modify fun s => { s with used := y :: s.used }
  return y

mutual

partial def Ty.show : Ty → String
  | .int => "Int" | .bool => "Bool" | .string => "String"
  | .list t => s!"List {t.showArg}"
  | .fn (.fn a b) c => s!"({(Ty.fn a b).show}) → {c.show}"
  | .fn a b => s!"{a.show} → {b.show}"
  | .var x => x
  | .record x args => " ".intercalate (x :: args.map (·.showArg))

/-- As the argument of a type. -/
partial def Ty.showArg (t : Ty) : String := match t with
  | .list _ | .record _ (_ :: _) | .fn .. => s!"({t.show})"
  | t => t.show

end

private def expectTy (pos : Pos) (wanted : Ty) (e : Pure) : M Unit := do
  unless e.ty == wanted do err pos s!"expected type {wanted.show}, but this has type {e.ty.show}"

/-- Where an expression is. Only `code` runs. -/
private inductive Place where
  | code | contract | law | predicate
  deriving BEq

/-- Check that `e` can be a value in Lean, and not only a proposition. -/
private def expectValue (pos : Pos) (e : Pure) (what : String := "an argument") : M Unit := do
  unless e.decidable do err pos s!"a condition that can't be tested can't be {what}"

private def mkBin (place : Place) (pos posA posB : Pos) (op : Op) (a b : Pure) : M Pure := do
  match op with
  | .add | .sub | .mul | .div | .mod | .lt | .le | .gt | .ge =>
    expectTy posA .int a; expectTy posB .int b
  | .and | .or | .imp => expectTy posA .bool a; expectTy posB .bool b
  | .eq | .ne => expectTy posB a.ty b
  | .append =>
    if a.ty matches .int | .bool | .var _ | .record .. then err pos s!"`++` joins strings or lists, not {a.ty.show}"
    expectTy posB a.ty b
  | .cons | .mem =>
    expectTy posB (.list a.ty) b
    expectValue posA a "in a list"
  | .same | .notSame => pure ()
  if place == .code && Pure.needsEquality op a b then
    let t := a.ty.element.show
    err pos s!"code can't compare values of type {t}, unless it is given a function such as `eq : {t} → {t} → Bool`"
  return match op, a.ty with
    | .eq, .var _ => .bin .same a b
    | .ne, .var _ => .bin .notSame a b
    | _, _ => .bin op a b

private def isNonzeroLiteral : Expr → Bool
  | .int _ n => n != 0
  | .neg _ (.int _ n) => n != 0
  | _ => false

/-- Can this be evaluated without calls, possible division by zero, or steps? -/
private partial def isPure : Expr → Bool
  | .ident .. | .int .. | .bool .. | .string .. => true
  | .list _ es => es.all isPure
  | .bin _ op a b => isPure a && isPure b && ((op != .div && op != .mod) || isNonzeroLiteral b)
  | .not _ a | .neg _ a => isPure a
  | .call _ f args => f == "length" && args.all isPure
  | .ite _ c a b => isPure c && isPure a && isPure b
  | .letIn .. | .assert .. | .cases .. | .make .. | .update .. => false
  | .quant .. => true
  | .field _ e _ => isPure e

private def isEmptyList : Expr → Bool
  | .list _ [] => true
  | _ => false

/-- What type an operand must have, given the other operand. Only `[]` needs this. -/
private def hintFrom (op : Op) (other : Ty) (otherIsLeft : Bool) : Option Ty :=
  match op, otherIsLeft with
  | .cons, true | .mem, true => some (.list other)
  | .cons, false | .mem, false => match other with | .list t => some t | _ => none
  | _, _ => some other

/-- Give the type parameters in `pattern` what they need for it to be the type of `e`. -/
private def bindTypes (pos : Pos) (τ : Types) (pattern : Ty) (e : Pure) : M Types := do
  let some τ := pattern.unify τ e.ty
    | err pos s!"expected type {(pattern.inst τ).show}, but this has type {e.ty.show}"
  return τ

/-- Is this an argument whose type can't be told yet, such as `[]` or a generic routine? -/
private def mustWait (env : Env) (τ : Types) (t : Ty) (a : Expr) : M Bool := do
  if (t.known τ).isSome then return false
  if isEmptyList a then return true
  let .ident _ g := a | return false
  return (env.lookup g).isNone && (← get).sigs.any fun s => s.name == g && !s.types.isEmpty

/-- The record that `e` must be, to take its field `f`, and the type of the field. -/
private def recordOf (pos : Pos) (e : Pure) (f : String) : M (CheckedRecord × Ty) := do
  let .record r args := e.ty | err pos s!"`{f}` is a field, but this has type {e.ty.show}, which isn't a record"
  let some rd := (← get).records.find? (·.name == r) | err pos s!"unknown record `{r}`"
  let some (_, t) := rd.fields.find? (·.1 == f) | err pos s!"`{r}` has no field `{f}`"
  return (rd, t.inst (rd.types.zip args))

/-- What the type parameters of a record stand for, as far as `want` says. -/
private def recordTypes (rd : CheckedRecord) (want : Option Ty) : Types :=
  match want with
  | some (.record r args) => if r == rd.name then rd.types.zip args else []
  | _ => []

/-- What the type parameters of a record stand for, as far as `want` and the fields of `old`
that are kept say. -/
private def seedTypes (rd : CheckedRecord) (want : Option Ty) (fields : List (Pos × String × Expr))
    (old : Option Pure) : Types :=
  let τ := recordTypes rd want
  match (old.map (·.ty) : Option Ty) with
  | some (.record _ args) =>
    let τold := rd.types.zip args
    rd.fields.foldl (init := τ) fun τ (f, t) =>
      if fields.any (·.2.1 == f) then τ else (t.unify τ (t.inst τold)).getD τ
  | _ => τ

/-- Check the names of the fields given when making a record. -/
private def checkFieldNames (rd : CheckedRecord) (supplied : List (Pos × String × Expr)) : M Unit := do
  for ((p, f, _), i) in supplied.zipIdx do
    unless rd.fields.any (·.1 == f) do err p s!"`{rd.name}` has no field `{f}`"
    if (supplied.take i).any (·.2.1 == f) then err p s!"`{f}` is already given"

/-- The fields given when making a record, in the order they were declared, and what the type
parameters stand for. `old` supplies those not given, for a copy of a record, and the copy
may have different types. `τ` is what is known of them from elsewhere. -/
private def orderFields (pos : Pos) (rd : CheckedRecord) (τ : Types) (supplied : List (Pos × Pos × String × Pure))
    (old : Option Pure := none) : M (List Pure × List Ty) := do
  let mut τ := τ
  let mut out := []
  for (f, t) in rd.fields do
    match supplied.find? (·.2.2.1 == f), old with
    | some (p, _, _, v), _ =>
      τ ← bindTypes p τ t v
      out := out ++ [v]
    | none, some e =>
      let (_, u) ← recordOf pos e f
      let v := Pure.field e rd.name f u
      let some τ' := t.unify τ u
        | err pos s!"the field `{f}` of the copy would have type {(t.inst τ).show}, but it has type {u.show}"
      τ := τ'
      out := out ++ [v]
    | none, none => err pos s!"`{rd.name}` needs a value for its field `{f}`"
  let types ← rd.types.mapM fun x => match τ.lookup x with
    | some t => pure t
    | none => err pos s!"can't tell what `{x}` stands for in this `{rd.name}`"
  return (out, types)

mutual

/-- Check an expression that can't fail. Outside of code, division is the total
mathematical function and quantifiers may range over a whole type. -/
private partial def checkPure (place : Place) (env : Env) (want : Option Ty) : Expr → M Pure
  | .ident pos x => do
    if let some e := env.lookup x then
      if e.ty matches .fn .. then err pos s!"`{x}` is a function and needs arguments"
      return e
    if (← get).predicates.any (·.name == x) then err pos s!"`{x}` is a predicate and needs arguments"
    if (← get).sigs.any (·.name == x) then err pos s!"`{x}` is a routine and needs arguments"
    if x == "result" then err pos "`result` can only be used in `ensures`"
    if place == .law then err pos s!"unknown name `{x}` (a law can't use the parameters, but it can begin with `∀ {x} : ...`)"
    err pos s!"unknown name `{x}`"
  | .int _ n => return .int n
  | .bool _ b => return .bool b
  | .string _ s => return .string s
  | .list pos es => do
    let mut elem := match want with | some (.list t) => some t | _ => none
    let mut out := []
    for e in es do
      let p ← checkPure place env elem e
      if let some t := elem then expectTy e.pos t p
      expectValue e.pos p "in a list"
      elem := some p.ty
      out := out ++ [p]
    match elem with
    | some t => return .list t out
    | none => err pos "can't tell what type of list `[]` is here"
  | .bin pos op a b => do
    let want := match op with | .append | .cons => want | _ => none
    if isEmptyList a then
      let pb ← checkPure place env want b
      let pa ← checkPure place env (hintFrom op pb.ty false) a
      mkBin place pos a.pos b.pos op pa pb
    else
      let wantA := match op, want with
        | .cons, some (.list t) => some t
        | .cons, _ => none
        | _, w => w
      let pa ← checkPure place env wantA a
      let pb ← checkPure place env (hintFrom op pa.ty true) b
      mkBin place pos a.pos b.pos op pa pb
  | .not _ a => do
    let p ← checkPure place env none a
    expectTy a.pos .bool p
    return .not p
  | .neg _ a => do
    let p ← checkPure place env none a
    expectTy a.pos .int p
    return .neg p
  | .call pos f args => do
    unless f == "length" do return ← checkApp place env want pos f args
    let [a] := args | err pos "`length` takes one argument"
    let p ← checkPure place env none a
    let .list _ := p.ty | err a.pos s!"`length` needs a list, but this has type {p.ty.show}"
    return .length p
  | .ite _ c a b => do
    let pc ← checkPure place env none c
    expectTy c.pos .bool pc
    expectValue c.pos pc "what `if` tests"
    let pa ← checkPure place env want a
    let pb ← checkPure place env (some pa.ty) b
    expectTy b.pos pa.ty pb
    for (e, p) in [(a, pa), (b, pb)] do expectValue e.pos p "a branch of `if`"
    return .ite pc pa pb
  | .make pos r fields => do
    let some rd := (← get).records.find? (·.name == r) | err pos s!"unknown record `{r}`"
    checkFields place env want pos rd fields none
  | .field pos e f => do
    let pe ← checkPure place env none e
    let (rd, t) ← recordOf pos pe f
    return .field pe rd.name f t
  | .update pos e fields => do
    let pe ← checkPure place env none e
    let .record r _ := pe.ty | err e.pos s!"expected a record, but this has type {pe.ty.show}"
    let some rd := (← get).records.find? (·.name == r) | err pos s!"unknown record `{r}`"
    checkFields place env want pos rd fields pe
  | .quant pos all x over body => do
    checkName pos x
    let (over, t) ← match over with
      | .inl t =>
        if place == .code then err pos "a quantifier over a whole type can only be used in a contract"
        pure (Sum.inl t, t)
      | .inr xs => do
        let p ← checkPure place env none xs
        let .list t := p.ty | err xs.pos s!"expected a list, but this has type {p.ty.show}"
        pure (Sum.inr p, t)
    let used := (← get).used
    let y ← fresh x
    let p ← checkPure place ((x, .var y t) :: env) none body
    -- `y` is out of scope from here on, so something else may use the name.
    modify fun s => { s with used }
    expectTy body.pos .bool p
    -- Only valid values count, as with the parameters of a routine.
    let p := match over, t.validity (← get).records (.var y t) with
      | .inl _, some v => .bin (if all then .imp else .and) v p
      | _, _ => p
    return .quant all y over p
  | .letIn pos .. | .assert pos .. | .cases pos .. =>
    err pos "`let`, `assert` and `match` can't be used in a contract"

/-- Check the fields of a new record, or of a copy of `old`. Fields such as `[]` come last,
because the others may settle their types. -/
private partial def checkFields (place : Place) (env : Env) (want : Option Ty) (pos : Pos) (rd : CheckedRecord)
    (fields : List (Pos × String × Expr)) (old : Option Pure) : M Pure := do
  checkFieldNames rd fields
  let mut τ := seedTypes rd want fields old
  let mut out := []
  for last in [false, true] do
    for (p, f, e) in fields do
      if isEmptyList e != last then continue
      let t := (rd.fields.lookup f).getD .int
      let v ← checkPure place env (t.known τ) e
      τ ← bindTypes e.pos τ t v
      expectValue e.pos v "a field"
      out := out ++ [(e.pos, p, f, v)]
  let (es, types) ← orderFields pos rd τ out old
  return .make rd.name types es

/-- Check an argument that has to be a function of type `t`. `run` says whether a routine is
to call it, as opposed to a predicate being about it. -/
private partial def checkFunction (place : Place) (env : Env) (run : Bool) (τ : Types) (t : Ty) (a : Expr) :
    M (Pure × Types) := do
  let .ident pos g := a | err a.pos s!"expected the name of a function of type {(t.inst τ).show}"
  if let some e := env.lookup g then return (e, ← bindTypes pos τ t e)
  let s ← get
  if g == s.self && place != .law then err pos s!"`{g}` can't be an argument in its own body or contract"
  let some sig := if place == .predicate then none else s.sigs.find? (·.name == g)
    | err pos s!"expected the name of a function of type {(t.inst τ).show}"
  -- Find out what the routine's type parameters stand for, from what is known of `t`.
  let (ps, r) := t.uncurry
  let (gs, gr) := sig.ty.uncurry
  let mismatch {α : Type} : M α := err pos s!"expected type {(t.inst τ).show}, but this has type {sig.ty.show}"
  unless ps.length == gs.length do mismatch
  let mut σ : Types := []
  for (p, q) in (ps ++ [r]).zip (gs ++ [gr]) do
    if let some u := p.known τ then
      let some σ' := q.unify σ u | mismatch
      σ := σ'
  unless sig.typeNames.all (σ.lookup · |>.isSome) do err pos s!"can't tell which types `{g}` is used with here"
  let ty := sig.ty.inst σ
  let τ ← bindTypes pos τ t (.routine g ty)
  if run && !sig.requires.isEmpty then
    err pos s!"`{g}` can't be an argument, because it has a `requires`: whatever calls it wouldn't know that"
  return (.routine g ty, τ)

/-- Check the use of a function or a predicate. -/
private partial def checkApp (place : Place) (env : Env) (want : Option Ty) (pos : Pos) (f : String) (args : List Expr) :
    M Pure := do
  if let some (.var g (.fn a b)) := env.lookup f then
    if place == .code then err pos s!"a quantifier can't call functions such as `{f}`, except in a contract"
    let (params, result) := (Ty.fn a b).uncurry
    return .app (.var g (.fn a b)) result (← checkArgs true (Ty.rigid params) params).1 pos
  if let some p := (← get).predicates.find? (·.name == f) then
    if place == .code then err pos s!"`{f}` is a predicate, so it can't be used in code"
    let s ← get
    return (Pure.holds f (← checkArgs false [] (p.params.map (·.2))).1).expand s.records s.predicates
  match place with
  | .code => err pos s!"a quantifier can't call routines such as `{f}`, except in a contract"
  | .predicate =>
    if (← get).sigs.any (·.name == f) then
      err pos s!"predicates can't call routines such as `{f}`, but they can have functions as parameters"
    err pos s!"unknown function or predicate `{f}`"
  | .contract =>
    let s ← get
    let some sig := if f == s.self then none else s.sigs.find? (·.name == f)
      | err pos s!"contracts can only call routines defined before this one, and `{f}` isn't"
    call sig
  | .law =>
    let some sig := (← get).sigs.find? (·.name == f)
      | err pos s!"unknown routine or predicate `{f}` (both must be defined before they are used)"
    call sig
where
  call (sig : Signature) : M Pure := do
    let (args, τ) ← checkArgs true ((want.bind (sig.result.unify [])).getD []) (sig.params.map (·.2))
    let sig := sig.instTypes τ
    return .app (.routine sig.name sig.ty) sig.result args pos
  checkArgs (run : Bool) (τ : Types) (params : List Ty) : M (List Pure × Types) := do
    unless args.length == params.length do
      err pos s!"`{f}` takes {params.length} argument(s), but is given {args.length}"
    let mut τ := τ
    let mut out : Array (Option Pure) := args.toArray.map fun _ => none
    -- Arguments such as `[]` come last, because the others may settle their types.
    for last in [false, true] do
      for ((a, t), i) in (args.zip params).zipIdx do
        if out[i]!.isSome || (!last && (← mustWait env τ t a)) then continue
        if t matches .fn .. then
          let (p, τ') ← checkFunction place env run τ t a
          τ := τ'; out := out.set! i (some p)
        else
          let p ← checkPure place env (t.known τ) a
          τ ← bindTypes a.pos τ t p
          expectValue a.pos p
          out := out.set! i (some p)
    return (out.toList.filterMap id, τ)

end

/-! ## Calls in contracts and laws

A law assumes the `requires` of a call where that is about the values the law quantifies
over. It must show the rest: whatever is about another routine's result, or about constants.
Contracts follow the same rule. They don't choose the parameters and `result`, so they must
show that those are allowed.

What is assumed goes next to the call, so that it doesn't weaken the rest of the law. Under
`∀ x` it is a premise, and under `∃ x` it is one more thing that `x` must satisfy. -/

/-- A quantified variable. The innermost comes first in a list of these. -/
private structure Bound where
  name : String
  all : Bool
  /-- Is the quantifier itself asserted, as opposed to denied or assumed? -/
  positive : Bool
  /-- Does the law choose the value? If not, it comes from a routine's result or a constant. -/
  given : Bool
  /-- Are we inside an operand, such as a side of `=`? Then nothing about the variable can
  be assumed here: that has to wait until we are back outside. -/
  outside : Bool := false
  deriving Inhabited

/-- Something to assume about the variable bound at `depth`, and anything outside it. -/
private structure Assumption where
  depth : Nat
  prop : Pure

private structure Guarded (α : Type) where
  val : α
  /-- Not part of `val` yet. -/
  assumed : List Assumption := []
  duties : List Duty := []
  deriving Inhabited

private def Guarded.map {α β : Type} (f : α → β) (g : Guarded α) : Guarded β := { g with val := f g.val }

/-- Change the statements that go with `g`. -/
private def Guarded.under {α : Type} (f : Pure → Pure) (g : Guarded α) : Guarded α :=
  { g with assumed := g.assumed.map fun a => { a with prop := f a.prop }
           duties := g.duties.map fun d => { d with prop := f d.prop } }

private def Guarded.and {α β γ : Type} (f : α → β → γ) (a : Guarded α) (b : Guarded β) : Guarded γ :=
  { val := f a.val b.val, assumed := a.assumed ++ b.assumed, duties := a.duties ++ b.duties }

private partial def Pure.conjuncts : Pure → List Pure
  | .bin .and a b => a.conjuncts ++ b.conjuncts
  | p => [p]

/-- Is this about values that the law chooses, and not about what a routine returns? Then
which is innermost? The law can choose functions too, unlike those that are parameters. -/
private def about (scope : List Bound) (p : Pure) : Option Nat := do
  let rec go : List Bound → List String → List (Nat × Bound)
    | [], _ => []
    | b :: rest, seen =>
      if seen.contains b.name || !p.mentions b.name then go rest (b.name :: seen)
      else (rest.length, b) :: go rest (b.name :: seen)
  let found := go scope []
  guard (p.routines.isEmpty && p.calledVars.all (fun f => scope.any (·.name == f)) && found.all (·.2.given))
  (found.head?).map (·.1)

/-- Put what is assumed next to `g`, except for what has to wait. -/
private def place (scope : List Bound) (positive : Bool) (g : Guarded Pure) : Guarded Pure := Id.run do
  let bound (a : Assumption) : Bound := scope[scope.length - 1 - a.depth]!
  let (wait, here) := g.assumed.partition (bound · |>.outside)
  let here := here.foldl (init := []) fun out a => if out.any (·.prop == a.prop) then out else out ++ [a]
  let here := here.mergeSort (·.depth ≤ ·.depth)
  let val := here.foldr (init := g.val) fun a p =>
    let b := bound a
    .bin (if b.all == (b.positive == positive) then .imp else .and) a.prop p
  let duties := g.duties.map fun d =>
    { d with prop := here.foldr (init := d.prop) fun a p => .bin .imp a.prop p }
  return { val, assumed := wait, duties }

mutual

/-- Go through the logical structure of a law. `known` holds wherever `e` matters. -/
private partial def guardProp (scope : List Bound) (positive : Bool) (known : List Pure) (e : Pure) :
    M (Guarded Pure) := do
  match e with
  | .not a => return (← guardProp scope (!positive) known a).map .not
  -- As in code, the right-hand side matters only if the left-hand side doesn't settle the answer.
  | .bin .and a b | .bin .imp a b =>
    let op := if e matches .bin .and .. then Op.and else .imp
    let a ← guardProp scope (if op == .and then positive else !positive) known a
    let b ← guardProp scope positive (known ++ a.val.conjuncts) b
    return a.and (.bin op) (b.under (.bin .imp a.val))
  | .bin .or a b =>
    let a ← guardProp scope positive known a
    let b ← guardProp scope positive known b
    return a.and (.bin .or) (b.under (.bin .imp (.not a.val)))
  | .quant all x over body =>
    let range : Guarded (Ty ⊕ Pure) ← match over with
      | .inl t => pure { val := .inl t }
      | .inr xs => do pure ((← guardValue scope known xs).map .inr)
    let given := match range.val with | .inl _ => true | .inr xs => (about scope xs).isSome
    let body ← guardProp ({ name := x, all, positive, given } :: scope) positive
      (known.filter (!·.mentions x)) body
    let close (p : Pure) : Pure :=
      if !p.mentions x && range.val matches .inl _ then p else .quant true x range.val p
    return place scope positive (range.and (fun r b => .quant all x r b) (body.under close))
  | .holds p args =>
    let sigs := (← get).sigs
    let partial_ := args.any fun
      | .routine f _ => sigs.any fun s => s.name == f && !s.requires.isEmpty
      | _ => false
    -- Write the predicate out, since what it has to assume depends on the routine.
    if partial_ then
      if let some p := (← get).predicates.find? (·.name == p) then
        let τ := (p.params.zip args).foldl (init := []) fun τ ((_, t), a) => (t.unify τ a.ty).getD τ
        let s ← get
        return ← guardProp scope positive known
          (((p.body.instTypes τ).subst ((p.params.map (·.1)).zip args)).expand s.records s.predicates)
    return place scope positive ((← guardValues scope known args).map (.holds p))
  | e => return place scope positive (← guardValue scope known e)

/-- Go through an operand, which is neither asserted nor denied. -/
private partial def guardValue (scope : List Bound) (known : List Pure) (e : Pure) : M (Guarded Pure) := do
  match e with
  | .var .. | .routine .. | .int _ | .bool _ | .string _ | .cases .. | .default _ => return { val := e }
  | .valid _ => return { val := e }
  | .make r ts es => return (← guardValues scope known es).map (.make r ts)
  | .field a r f t => return (← guardValue scope known a).map (.field · r f t)
  | .list t es => return (← guardValues scope known es).map (.list t)
  | .neg a => return (← guardValue scope known a).map .neg
  | .length a => return (← guardValue scope known a).map .length
  | .value a => return (← guardValue scope known a).map .value
  | .ite c a b =>
    let c ← guardValue scope known c
    let a ← guardValue scope (known ++ c.val.conjuncts) a
    let b ← guardValue scope known b
    let branches := (a.under (.bin .imp c.val)).and Prod.mk (b.under (.bin .imp (.not c.val)))
    return c.and (fun c (a, b) => .ite c a b) branches
  | .not _ | .bin .and .. | .bin .or .. | .bin .imp .. | .quant .. | .holds .. | .forallTypes .. =>
    guardProp (scope.map ({ · with outside := true })) true known e
  | .bin op a b => return (← guardValue scope known a).and (.bin op) (← guardValue scope known b)
  | .app f t args pos =>
    let args ← guardValues scope known args
    for a in args.val do expectValue pos a
    let mut out := args.map fun args => Pure.app f t args pos
    let .routine f _ := f | return out
    let some sig := (← get).sigs.find? (·.name == f) | return out
    let s ← get
    let sig := sig.instExpand s.records s.predicates
      ((sig.params.zip args.val).foldl (init := []) fun τ ((_, t), a) => (t.unify τ a.ty).getD τ)
    for (c, p) in sig.requires.flatMap (fun c => c.prop.conjuncts.map (c, ·)) do
      let p := p.subst ((sig.params.map (·.1)).zip args.val)
      if known.contains p then continue
      match about scope p with
      | some depth => out := { out with assumed := out.assumed ++ [{ depth, prop := p }] }
      | none =>
        let duty : Duty := { pos, routine := f, clause := c.name, text := c.text, prop := p }
        out := { out with duties := out.duties ++ [duty] }
    return out

private partial def guardValues (scope : List Bound) (known : List Pure) (es : List Pure) :
    M (Guarded (List Pure)) := do
  let mut out : Guarded (List Pure) := { val := [] }
  for e in es do out := out.and (fun es e => es ++ [e]) (← guardValue scope known e)
  return out

end

/-- Check the names of some type parameters. -/
private def checkTypeNames (types : List (Pos × String)) : M (List String) := do
  let module := (← get).module
  let mut out := []
  for (pos, x) in types do
    unless x.front.isUpper do err pos s!"`{x}` must start with a capital letter, because it is a type"
    -- The generated files rely on these.
    if (module :: "Int Bool String List Nat Type Prop Sort True False Leafel Predicate Nonempty Option Unit Except Valid".splitOn " ").contains x then
      err pos s!"`{x}` is reserved: choose another name"
    if out.contains x then err pos s!"`{x}` is already a type parameter"
    if (← get).records.any (·.name == x) then err pos s!"`{x}` is a record: choose another name"
    out := out ++ [x]
  return out

/-- Check a clause, given what is `known` about the variables in scope. -/
private def checkSpec (env : Env) (c : Clause) (place : Place := .contract) (known : List Spec := []) : M Spec := do
  let types ← checkTypeNames c.types
  let p ← checkPure place env none c.expr
  expectTy c.expr.pos .bool p
  -- A law holds for all types, and so do the calls in it.
  let close (p : Pure) := if types.isEmpty then p else .forallTypes types p
  let spec : Spec := { pos := c.pos, name := c.name, text := c.text, prop := close p }
  if !p.calls then return spec
  let g ← guardProp [] true (known.flatMap (·.prop.conjuncts)) p
  return { spec with prop := close g.val, duties := g.duties.map fun d => { d with prop := close d.prop } }

/-- Check a clause that names a theorem about the routine. -/
private def checkGoal (env : Env) (c : Clause) (place : Place := .contract) (known : List Spec := []) : M Spec := do
  checkClauseName c (← get).clauses
  modify fun s => { s with clauses := c.name :: s.clauses }
  checkSpec env c place known

mutual

/-- Lower `e`, then carry on with its value. `name` is what to call the value. -/
private partial def lower (env : Env) (want : Option Ty) (name : String) (e : Expr)
    (k : Pure → M Core) : M Core := do
  if isPure e then return ← k (← checkPure .code env want e)
  match e with
  | .list pos es => do
    let elem := match want with | some (.list t) => some t | _ => none
    lowerAll env (es.map fun e => (e, elem)) fun ps => do
      let t := (ps.head?.map (·.ty)).getD .int
      for (e, p) in es.zip ps do expectTy e.pos t p
      if es.isEmpty then err pos "can't tell what type of list `[]` is here"
      k (.list t ps)
  -- The right-hand side runs only if the left-hand side doesn't settle the answer.
  | .bin pos .and a b => if isPure b then strict pos .and a b else lower env want name (.ite pos a b (.bool pos false)) k
  | .bin pos .or a b => if isPure b then strict pos .or a b else lower env want name (.ite pos a (.bool pos true) b) k
  | .bin pos .imp a b => if isPure b then strict pos .imp a b else lower env want name (.ite pos a b (.bool pos true)) k
  | .bin pos op a b => strict pos op a b
  | .not _ a => lower env none "r" a fun p => do expectTy a.pos .bool p; k (.not p)
  | .neg _ a => lower env none "r" a fun p => do expectTy a.pos .int p; k (.neg p)
  | .call pos f args => do
    if f == "length" then
      let [a] := args | err pos "`length` takes one argument"
      return ← lower env none "r" a fun p => do
        let .list _ := p.ty | err a.pos s!"`length` needs a list, but this has type {p.ty.show}"
        k (.length p)
    if let some (.var g (.fn a b)) := env.lookup f then
      let t := Ty.fn a b
      let (params, result) := t.uncurry
      unless args.length == params.length do
        err pos s!"`{f}` takes {params.length} argument(s), but is given {args.length}"
      return ← lowerArgs env (Ty.rigid params) (args.zip params) fun ps _ => do
        let x ← fresh name
        return .call pos x (.param g t result) ps (← k (.var x result))
    if (← get).predicates.any (·.name == f) then err pos s!"`{f}` is a predicate, so it can't be used in code"
    let some sig := (← get).sigs.find? (·.name == f)
      | err pos s!"unknown routine `{f}` (routines must be defined before they are used)"
    unless args.length == sig.params.length do
      err pos s!"`{f}` takes {sig.params.length} argument(s), but is given {args.length}"
    -- A routine can only call itself with the types it was given.
    let τ := if f == (← get).self then Ty.rigid sig.types else (want.bind (sig.result.unify [])).getD []
    lowerArgs env τ (args.zip (sig.params.map (·.2))) fun ps τ => do
      let s ← get
      let sig := sig.instExpand s.records s.predicates τ
      let x ← fresh name
      return .call pos x (.routine sig) ps (← k (.var x sig.result))
  | .letIn pos x v body => do
    unless x == "_" do checkName pos x
    lower env none x v fun p => bindLet x p fun env' => lower (env' ++ env) want name body k
  | .assert pos x text p body => do
    let spec ← checkGoal env { pos, name := x, text, expr := p }
    return .assert spec (← lower env want name body k)
  | .field pos e f => lower env none "r" e fun p => do
    let (rd, t) ← recordOf pos p f
    k (.field p rd.name f t)
  | .make pos r fields => do
    let some rd := (← get).records.find? (·.name == r) | err pos s!"unknown record `{r}`"
    makeRecord pos rd fields none
  | .update pos e fields => lower env none "r" e fun old => do
    let .record r _ := old.ty | err e.pos s!"expected a record, but this has type {old.ty.show}"
    let some rd := (← get).records.find? (·.name == r) | err pos s!"unknown record `{r}`"
    makeRecord pos rd fields old
  -- A branch in the middle of an expression.
  | e => do
    let m ← lowerTail env want e
    let t := m.resultTy
    let x ← fresh name
    match ← k (.var x t) with
    | .ret pos (.var y t') => return if x == y then m else .join x t m (.ret pos (.var y t'))
    | k => return .join x t m k
where
  strict (pos : Pos) (op : Op) (a b : Expr) : M Core := do
    let want := match op with | .append => want | _ => none
    lower env want "r" a fun pa => lower env (hintFrom op pa.ty true) "r" b fun pb => do
      let canFail := (op == .div || op == .mod) && !isNonzeroLiteral b
      let p ← mkBin .code pos a.pos b.pos op pa pb
      unless canFail do return ← k p
      let x ← fresh name
      return .call pos x (if op == .div then .div else .mod) [pa, pb] (← k (.var x .int))
  /-- Make a record, evaluating the fields in the order they are written. -/
  makeRecord (pos : Pos) (rd : CheckedRecord) (fields : List (Pos × String × Expr)) (old : Option Pure) : M Core := do
    checkFieldNames rd fields
    let τ := seedTypes rd want fields old
    lowerArgs env τ (fields.map fun (_, f, e) => (e, (rd.fields.lookup f).getD .int)) fun vs τ => do
      let supplied := (fields.zip vs).map fun ((p, f, e), v) => (e.pos, p, f, v)
      let (args, types) ← orderFields pos rd τ supplied old
      let x ← fresh (if name == "r" then rd.name.decapitalize else name)
      return .make pos x rd.name types args (← k (.var x (.record rd.name types)))

private partial def bindLet (x : String) (p : Pure) (k : Env → M Core) : M Core := do
  if let .var .. := p then return ← k [(x, p)]
  let y ← fresh x
  return .letIn y p (← k [(x, .var y p.ty)])

private partial def lowerAll (env : Env) (es : List (Expr × Option Ty)) (k : List Pure → M Core) :
    M Core :=
  match es with
  | [] => k []
  | (e, want) :: es => lower env want "r" e fun p => lowerAll env es fun ps => k (p :: ps)

/-- Lower the arguments of a call, and find out what the type parameters of its routine
stand for. Arguments such as `[]` come last, because the others may settle their types.
That doesn't change the order of any steps, since those arguments have none. -/
private partial def lowerArgs (env : Env) (τ : Types) (args : List (Expr × Ty)) (k : List Pure → Types → M Core) :
    M Core :=
  go false τ args.zipIdx [] []
where
  go (last : Bool) (τ : Types) (todo later : List ((Expr × Ty) × Nat)) (done : List (Nat × Pure)) : M Core :=
    match todo with
    | [] =>
      if later.isEmpty then k ((done.mergeSort (·.1 ≤ ·.1)).map (·.2)) τ else go true τ later [] done
    | ((a, t), i) :: todo => do
      if !last && (← mustWait env τ t a) then return ← go last τ todo (later ++ [((a, t), i)]) done
      if t matches .fn .. then
        let (p, τ) ← checkFunction .code env true τ t a
        return ← go last τ todo later ((i, p) :: done)
      lower env (t.known τ) "r" a fun p => do go last (← bindTypes a.pos τ t p) todo later ((i, p) :: done)

/-- Lower an expression whose value is the final result, keeping its branches. -/
private partial def lowerTail (env : Env) (want : Option Ty) : Expr → M Core
  | .ite _ c a b =>
    lower env none "c" c fun pc => do
      expectTy c.pos .bool pc
      let ca ← lowerTail env want a
      let cb ← lowerTail env (some ca.resultTy) b
      unless ca.resultTy == cb.resultTy do
        err b.pos s!"expected type {ca.resultTy.show}, but this has type {cb.resultTy.show}"
      return .ite pc ca cb
  | .letIn pos x v body => do
    unless x == "_" do checkName pos x
    lower env none x v fun p => bindLet x p fun env' => lowerTail (env' ++ env) want body
  | .assert pos x text p body => do
    let spec ← checkGoal env { pos, name := x, text, expr := p }
    return .assert spec (← lowerTail env want body)
  | .cases pos xs ifNil ifCons => do
    if let some (head, tail, _) := ifCons then
      for x in [head, tail] do unless x == "_" do checkName pos x
    lower env none "xs" xs fun pxs => do
      let .list t := pxs.ty | err xs.pos s!"`match` needs a list, but this has type {pxs.ty.show}"
      let cn ← ifNil.mapM (lowerTail env want)
      let some (head, tail, ifCons) := ifCons | do
        let some cn := cn | err pos "`match` needs at least one case"
        -- Nothing else sees these names, so they can be used again.
        let used := (← get).used
        let h ← fresh "x"
        let r ← fresh "rest"
        modify fun s => { s with used }
        return .cases pxs cn h r (.omitted pos false cn.resultTy)
      let h ← fresh head
      let r ← fresh tail
      let want := (cn.map (·.resultTy)).or want
      let cc ← lowerTail ((tail, .var r (.list t)) :: (head, .var h t) :: env) want ifCons
      let some cn := cn | return .cases pxs (.omitted pos true cc.resultTy) h r cc
      unless cn.resultTy == cc.resultTy do
        err ifCons.pos s!"expected type {cn.resultTy.show}, but this has type {cc.resultTy.show}"
      return .cases pxs cn h r cc
  | e => lower env want "r" e fun p => do
      if let some t := want then expectTy e.pos t p
      return .ret e.start p

private partial def Core.resultTy : Core → Ty
  | .ret _ p => p.ty
  | .omitted _ _ t => t
  | .call _ _ _ _ k | .letIn _ _ k | .assert _ k | .join _ _ _ k | .ite _ k _ | .make _ _ _ _ _ k
  | .cases _ k _ _ _ => k.resultTy

end

/-- The routines that are arguments of others. -/
partial def Core.passed : Core → List String
  | .ret .. | .omitted .. => []
  | .call _ _ _ args k => args.flatMap (·.routines) ++ k.passed
  | .letIn _ _ k | .assert _ k | .make _ _ _ _ _ k => k.passed
  | .ite _ a b | .cases _ a _ _ b | .join _ _ a b => a.passed ++ b.passed

/-- Is the routine, passed as an argument, the same as a pure function? Only if every
argument it can be given is valid. Otherwise it is correct only for some. -/
def Signature.passedPure (recs : List CheckedRecord) (sig : Signature) : Bool :=
  sig.params.all fun (_, t) => !t.hasRecord || (t.validity recs (.var "x" t)).isNone

private partial def Core.calls (f : String) : Core → Bool
  | .ret .. | .omitted .. => false
  | .call _ _ (.routine sig) _ k => sig.name == f || k.calls f
  | .call _ _ _ _ k | .letIn _ _ k | .assert _ k | .make _ _ _ _ _ k => k.calls f
  | .ite _ a b | .cases _ a _ _ b | .join _ _ a b => a.calls f || b.calls f

private def checkNewName (pos : Pos) (x : String) : M Unit := do
  checkName pos x
  let s ← get
  if s.sigs.any (·.name == x) || s.predicates.any (·.name == x) then err pos s!"`{x}` is already defined"

/-- Check some type parameters. The arguments must settle what they stand for. -/
private def checkTypes (f : String) (types : List (Pos × String)) (params : List (Pos × String × Ty)) : M (List String) := do
  let names ← checkTypeNames types
  for (pos, x) in types do
    unless params.any (·.2.2.vars.contains x) do err pos s!"`{f}` needs a parameter whose type mentions `{x}`"
  return names

private def checkParams (pos : Pos) (f : String) (ps : List (Pos × String × Ty)) : M (List (String × Ty)) := do
  if ps.isEmpty then err pos s!"`{f}` needs at least one parameter"
  let mut params := []
  for (pos, x, t) in ps do
    checkName pos x
    if params.any (fun (y, _) => y == x) then err pos s!"`{x}` is already a parameter"
    params := params ++ [(x, t)]
  return params

private def checkPredicate (p : Predicate) : M CheckedPredicate := do
  checkNewName p.pos p.name
  let types ← checkTypes p.name p.types p.params
  let params ← checkParams p.pos p.name p.params
  modify fun s => { s with used := params.map (·.1) }
  let body ← checkPure .predicate (params.map fun (x, t) => (x, .var x t)) none p.body
  expectTy p.body.pos .bool body
  return { name := p.name, types, params, body }

/-- Names that Lean gives to things about a structure, which fields can't have. -/
private def structureNames : List String :=
  "mk rd recOn casesOn noConfusion noConfusionType below brecOn ibelow binductionOn ctorIdx toCtorIdx inj injEq ext ext_iff eta".splitOn " "

private def checkRecord (r : Record) : M CheckedRecord := do
  let s ← get
  if s.records.any (·.name == r.name) then err r.pos s!"`{r.name}` is already defined"
  unless r.name.front.isUpper do err r.pos s!"`{r.name}` must start with a capital letter, because it is a type"
  if (s.module :: "Int Bool String List Nat Type Prop Sort True False Leafel Predicate Nonempty Option Unit Except Valid".splitOn " ").contains r.name then
    err r.pos s!"`{r.name}` is reserved: choose another name"
  if r.fields.isEmpty then err r.pos s!"`{r.name}` needs at least one field"
  for (pos, x) in r.types do
    if x == r.name then err pos s!"`{x}` is the name of the record: choose another name"
  let types ← checkTypeNames r.types
  for (pos, x) in r.types do
    unless r.fields.any (·.2.2.vars.contains x) do err pos s!"`{r.name}` needs a field whose type mentions `{x}`"
  let mut fields := []
  for (pos, f, t) in r.fields do
    checkName pos f
    if structureNames.contains f then err pos s!"`{f}` is reserved: choose another name"
    if fields.any (·.1 == f) then err pos s!"`{f}` is already a field"
    if t.records.contains r.name then err pos s!"`{r.name}` can't contain itself"
    fields := fields ++ [(f, t)]
  modify fun s => { s with used := fields.map (·.1) }
  let env : Env := fields.map fun (f, t) => (f, .var f t)
  let mut invariant := []
  for c in r.invariant do
    checkClauseName c (invariant.map (·.name))
    let spec ← checkSpec env c
    for f in spec.prop.routines do
      if (s.sigs.find? (·.name == f)).any (!·.requires.isEmpty) then
        err c.pos s!"an invariant can only call routines without a `requires`, and `{f}` has one"
    invariant := invariant ++ [spec]
  return { name := r.name, types, fields, invariant, after := s.sigs.length }

private def checkRoutine (module : String) (sigs : List Signature) (predicates : List CheckedPredicate)
    (records : List CheckedRecord) (bodies : List (String × Core)) (r : Routine) : Except SourceError CheckedRoutine := do
  let go : M CheckedRoutine := do
    checkNewName r.pos r.name
    -- The routine's own name is off limits for variables: the code has to refer to it.
    modify fun s => { s with used := ["result", r.name] ++ sigs.map (·.name) }
    let outside := (← get).used
    let types ← checkTypes r.name r.types r.params
    let params ← checkParams r.pos r.name r.params
    let mut renamed := []
    for (x, t) in params do renamed := renamed ++ [(x, ← fresh x, t)]
    let env : Env := renamed.map fun (x, y, t) => (x, .var y t)
    for (c, i) in r.requires.zipIdx do checkClauseName c ((r.requires.take i).map (·.name))
    let requires ← r.requires.mapM (checkSpec env)
    let ensures ← r.ensures.mapM (checkGoal (("result", .var "result" r.result) :: env) · (known := requires))
    let sig : Signature := { name := r.name, types := types.map .var, params := renamed.map (·.2), result := r.result,
                             requires, ensures }
    modify fun s => { s with sigs := sigs ++ [sig] }
    -- The parameters aren't in scope in the laws, which may use their names.
    let used := (← get).used
    modify fun s => { s with used := outside }
    let laws ← r.satisfies.mapM (checkGoal [] · .law)
    modify fun s => { s with used }
    let body ← lowerTail env (some r.result) r.body
    -- A law sees the body of every routine it names. That body is the same as a function only
    -- if the routines it passes to others are.
    let impure (b : Core) := b.passed.find? fun g => (sigs.find? (·.name == g)).any (!·.passedPure records)
    for law in laws do
      for f in (law.prop.routines ++ law.duties.flatMap (·.prop.routines)).eraseDups do
        let passed := if f == r.name then impure body else (bodies.lookup f).bind impure
        if let some g := passed then
          err law.pos s!"a law can't name `{f}` yet: it sees the body of `{f}`, which passes `{g}` to another routine, and `{g}` takes a record with an invariant"
    return { sig, pos := r.pos, recursive := body.calls r.name, laws, body }
  (·.1) <$> go.run { sigs, predicates, records, module, self := r.name }

def checkFile (module : String) (ds : List Decl) : Except SourceError CheckedFile := do
  let mut out : CheckedFile := {}
  for (d, index) in ds.zipIdx do
    let sigs := out.routines.map (·.sig)
    let state : State := { sigs, module, predicates := out.predicates, records := out.records }
    match d with
    | .routine r =>
      let bodies := out.routines.map fun r => (r.sig.name, r.body)
      out := { out with routines := out.routines ++ [← checkRoutine module sigs out.predicates out.records bodies r] }
    | .predicate p =>
      let (p, _) ← (checkPredicate p).run state
      out := { out with predicates := out.predicates ++ [{ p with after := sigs.length, index }] }
    | .record r =>
      let (r, _) ← (checkRecord r).run state
      out := { out with records := out.records ++ [{ r with index }] }
  return out

/-- Check an expression to be evaluated on its own. -/
def checkExpr (sigs : List Signature) (records : List CheckedRecord) (e : Expr) : Except SourceError (Core × Ty) := do
  let core ← (·.1) <$> (lowerTail [] none e).run { sigs, records, module := "", used := sigs.map (·.name) }
  return (core, core.resultTy)

end Leafel
