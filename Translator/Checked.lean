import Translator.Syntax

/-! The checked program, as the checker produces it and the generator reads it: types,
expressions (`Pure`), contracts (`Spec`), signatures, and bodies lowered to `Core`, in which
every step that could fail (a call or a division) stands on its own. -/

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

/-! ## Expressions -/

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
  pos : Pos := ⟨0, 0⟩
  /-- The type parameters. -/
  types : List String := []
  fields : List (String × Ty)
  /-- Statements about the fields, which are variables named after them. The calls in them
  must be allowed, as in contracts. -/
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

/-- The type, as Lean writes it. -/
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

/-! ## Bodies -/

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
/-- The conjuncts of `p`, which is `a ∧ b ∧ ...`. -/
partial def Pure.conjuncts : Pure → List Pure
  | .bin .and a b => a.conjuncts ++ b.conjuncts
  | p => [p]

/-- The routines that are arguments of others. -/
partial def Core.passed : Core → List String
  | .ret .. | .omitted .. => []
  | .call _ _ _ args k => args.flatMap (·.routines) ++ k.passed
  | .letIn _ _ k | .assert _ k | .make _ _ _ _ _ k => k.passed
  | .ite _ a b | .cases _ a _ _ b | .join _ _ a b => a.passed ++ b.passed

end Leafel
