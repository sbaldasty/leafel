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
  | .record _ args | .bridged _ args => args.flatMap vars
  | .list t => t.vars
  | .fn a b => a.vars ++ b.vars
  | .var x => [x]

/-- Replace type parameters. -/
partial def Ty.inst (τ : Types) : Ty → Ty
  | .var x => (τ.lookup x).getD (.var x)
  | .list t => .list (t.inst τ)
  | .fn a b => .fn (a.inst τ) (b.inst τ)
  | .record r args => .record r (args.map (inst τ))
  | .bridged r args => .bridged r (args.map (inst τ))
  | t => t

/-- Find out what the type parameters in `pattern` stand for if it is to be `t`. -/
partial def Ty.unify (τ : Types) (pattern t : Ty) : Option Types :=
  match pattern, t with
  | .var x, t => match τ.lookup x with
    | some u => if u == t then some τ else none
    | none => if t matches .fn .. then none else some ((x, t) :: τ)
  | .list a, .list b => unify τ a b
  | .fn a b, .fn c d => do unify (← unify τ a c) b d
  | .record r as, .record r' bs | .bridged r as, .bridged r' bs =>
    if r != r' || as.length != bs.length then none else (as.zip bs).foldlM (fun τ (a, b) => unify τ a b) τ
  | a, b => if a == b then some τ else none

/-- The records that a type mentions. -/
partial def Ty.records : Ty → List String
  | .record r args => r :: args.flatMap records
  | .bridged _ args => args.flatMap records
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
  /-- A predicate (`result = none`) or a function that a Lean file defines. Each argument
  that is a function is followed by its domain, a `lam`. -/
  | bridged (name : String) (args : List Pure) (result : Option Ty)
  /-- A condition on some arguments, `fun x'1 x'2 => body`: the domain of a function. -/
  | lam (params : List (String × Ty)) (body : Pure)
  /-- That the function `f` is defined at these arguments: its code returns a valid result. -/
  | allows (f : Pure) (args : List Pure)
  deriving Inhabited, BEq

/-- The expressions directly inside this one, in order. -/
def Pure.children : Pure → List Pure
  | .list _ es | .holds _ es | .make _ _ es | .bridged _ es _ => es
  | .bin _ a b => [a, b]
  | .not a | .neg a | .length a | .value a | .forallTypes _ a | .field a .. | .valid a | .lam _ a => [a]
  | .ite c a b | .cases c a _ _ b => [c, a, b]
  | .quant _ _ over body => (match over with | .inl _ => [] | .inr xs => [xs]) ++ [body]
  | .app f _ args _ | .allows f args => f :: args
  | _ => []

/-- Apply `f` to each expression directly inside this one, and keep the rest. A traversal
handles what is special to it, and leaves the other cases to this. -/
def Pure.mapChildren (f : Pure → Pure) : Pure → Pure
  | .list t es => .list t (es.map f)
  | .bin op a b => .bin op (f a) (f b)
  | .not a => .not (f a)
  | .neg a => .neg (f a)
  | .length a => .length (f a)
  | .value a => .value (f a)
  | .ite c a b => .ite (f c) (f a) (f b)
  | .quant all x over body => .quant all x (match over with | .inl t => .inl t | .inr xs => .inr (f xs)) (f body)
  | .cases xs a h t b => .cases (f xs) (f a) h t (f b)
  | .app g t args pos => .app (f g) t (args.map f) pos
  | .holds p args => .holds p (args.map f)
  | .forallTypes xs body => .forallTypes xs (f body)
  | .make r ts es => .make r ts (es.map f)
  | .field e r n t => .field (f e) r n t
  | .valid e => .valid (f e)
  | .bridged p args t => .bridged p (args.map f) t
  | .lam xs body => .lam xs (f body)
  | .allows g args => .allows (f g) (args.map f)
  | e => e

/-- This expression and every one inside it, each before those inside it. -/
partial def Pure.subterms (e : Pure) : List Pure := e :: e.children.flatMap subterms

partial def Pure.ty : Pure → Ty
  | var _ t | routine _ t | default t => t
  | int _ | neg _ | length _ => .int
  | bool _ | not _ | quant .. | value _ | holds .. | forallTypes .. | valid _ | bridged _ _ none | allows .. => .bool
  | bridged _ _ (some t) => t
  | lam xs _ => xs.foldr (fun (_, t) r => .fn t r) .bool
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

/-- Replace type parameters. The cases are those that hold a type. -/
partial def Pure.instTypes (τ : Types) : Pure → Pure
  | var x t => var x (t.inst τ)
  | routine f t => routine f (t.inst τ)
  | default t => default (t.inst τ)
  | list t es => list (t.inst τ) (es.map (instTypes τ))
  | app f t args pos => app (f.instTypes τ) (t.inst τ) (args.map (instTypes τ)) pos
  | forallTypes xs body => forallTypes xs (body.instTypes (τ.filter (!xs.contains ·.1)))
  | quant all x over body =>
    quant all x (match over with | .inl t => .inl (t.inst τ) | .inr xs => .inr (xs.instTypes τ)) (body.instTypes τ)
  | make r ts es => make r (ts.map (·.inst τ)) (es.map (instTypes τ))
  | field e r f t => field (e.instTypes τ) r f (t.inst τ)
  | bridged p args t => bridged p (args.map (instTypes τ)) (t.map (·.inst τ))
  | lam xs body => lam (xs.map fun (x, t) => (x, t.inst τ)) (body.instTypes τ)
  | e => e.mapChildren (instTypes τ)

partial def Pure.mentions (x : String) : Pure → Bool
  | var y _ | routine y _ => x == y
  | quant _ y over body =>
    (match over with | .inl _ => false | .inr xs => xs.mentions x) || (x != y && body.mentions x)
  | cases xs a h t b => xs.mentions x || a.mentions x || (x != h && x != t && b.mentions x)
  | lam xs body => !xs.any (·.1 == x) && body.mentions x
  | e => e.children.any (mentions x)

/-- The first type from Lean that this type mentions. -/
partial def Ty.leanName : Ty → Option String
  | .bridged x _ => some x
  | .record _ args => args.findSome? leanName
  | .list t => t.leanName
  | .fn a b => a.leanName <|> b.leanName
  | _ => none

/-- Does this type mention a type from Lean? -/
def Ty.fromLean (t : Ty) : Bool := t.leanName.isSome

/-- Might values of this type have no test for equality? -/
def Ty.opaque (t : Ty) : Bool := !t.vars.isEmpty || t.fromLean

/-- Does this compare values of a type that might not have a test for equality? Comparing a
list with `[]` doesn't need one. -/
def Pure.needsEquality (op : Op) (a b : Pure) : Bool :=
  match op with
  | .eq | .ne | .same | .notSame => a.ty.opaque && !(a matches .list _ []) && !(b matches .list _ [])
  | .mem => a.ty.opaque
  | _ => false

/-- Can Lean decide whether this is true? Or, if it isn't a `Bool`, can it be a value? -/
partial def Pure.decidable : Pure → Bool
  | .bin op a b => a.decidable && b.decidable && !Pure.needsEquality op a b
  | .valid _ | .quant _ _ (.inl _) _ | .holds .. | .forallTypes .. | .bridged _ _ none | .lam .. | .allows .. => false
  -- A domain is never a value, but it is only ever an argument of something from Lean.
  | .bridged _ args (some _) => args.all fun a => a matches .lam .. || a.decidable
  | e => e.children.all decidable

/-- The routines that are mentioned, whether or not they are called. -/
def Pure.routines (e : Pure) : List String :=
  e.subterms.filterMap fun | routine f _ => some f | _ => none

/-- The variables that are called as functions, or said to be defined somewhere. -/
def Pure.calledVars (e : Pure) : List String :=
  e.subterms.filterMap fun | app (var g _) .. | allows (var g _) _ => some g | _ => none

/-- Does this use something defined in Lean? -/
def Pure.usesLean (e : Pure) : Bool := e.subterms.any (· matches .bridged ..)

/-- Does this depend on a routine, or on what a function returns? Something defined in Lean
counts, since a routine's code can't see it. -/
def Pure.calls (p : Pure) : Bool := !p.routines.isEmpty || !p.calledVars.isEmpty || p.usesLean

/-- Can `leafel eval` test this contract? A function it calls might fail, or never return. -/
def Pure.testable (p : Pure) : Bool := p.decidable && !p.calls

/-- Rename the routines: those that are called with `call`, and those that are values, such as
arguments, with `value`, which is also told the type. -/
partial def Pure.renameRoutines (call : String → String) (value : String → Ty → String := fun f _ => call f) :
    Pure → Pure
  | app (routine f t) r args pos => app (routine (call f) t) r (args.map (renameRoutines call value)) pos
  | routine f t => routine (if t matches .fn .. then value f t else call f) t
  | e => e.mapChildren (renameRoutines call value)

/-- The routines that are values rather than called, such as arguments of other routines, and
their types there. -/
partial def Pure.valueRoutines : Pure → List (String × Ty)
  | app (routine _ _) _ args _ => args.flatMap valueRoutines
  | routine f t@(.fn ..) => [(f, t)]
  | e => e.children.flatMap valueRoutines

/-- Replace variables, renaming bound variables that would capture. -/
partial def Pure.subst (σ : List (String × Pure)) : Pure → Pure
  | var x t => match σ.lookup x with
    | some (var y t) => var y t
    | some e => if e.ty == .bool then value e else e
    | none => var x t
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
  | lam xs body =>
    let names := xs.map (·.1)
    let ys := xs.foldl (init := []) fun ys (x, _) => ys ++ [fresh names ys body x]
    lam (ys.zip (xs.map (·.2))) (body.subst ((xs.zip ys).map (fun ((x, t), y) => (x, var y t)) ++ σ))
  | e => e.mapChildren (subst σ)
where
  /-- A name based on `y` for a variable bound in `body`, where the variables in `bound`
  are being renamed and the names in `taken` can't be used. -/
  fresh (bound taken : List String) (body : Pure) (y : String) : String :=
    if taken.contains y || σ.any (·.2.mentions y) || (!bound.contains y && body.mentions y)
    then fresh bound taken body (y ++ "'") else y

/-- Something that must hold for a call in a contract or a law to be allowed. -/
structure Duty where
  pos : Pos
  /-- The routine called, and the clause of its `requires`. For a function that is a
  variable, the clause is `allows`, and there is no text. -/
  routine : String
  clause : String
  text : String
  prop : Pure
  deriving Inhabited

/-- What must be shown, in a sentence about `caller`, such as "the invariant of `Range`". -/
def Duty.description (d : Duty) (caller : String) : String :=
  if d.clause == "allows" then s!"{caller} calls `{d.routine}`, which must allow its arguments"
  else s!"{caller} calls `{d.routine}`, which requires `{d.text}`"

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

/-- A predicate or function that a Lean file defines. -/
structure CheckedBridged where
  pos : Pos
  name : String
  types : List String
  params : List (String × Ty)
  /-- `none` for a predicate. -/
  result : Option Ty
  deriving Inhabited

/-- A type that a Lean file defines. -/
structure CheckedLeanType where
  pos : Pos
  name : String
  types : List String
  deriving Inhabited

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

/-- Does a value of this type contain records? A value of a type from Lean may, through its
type arguments. -/
def Ty.hasRecord : Ty → Bool
  | .record _ _ => true
  | .list t => t.hasRecord
  | .fn a b => a.hasRecord || b.hasRecord
  | .bridged _ args => args.attach.any fun ⟨a, _⟩ => a.hasRecord
  | _ => false

mutual

/-- The type, as the source writes it, or with `qualify` as Lean does: a type from Lean is
then in the namespace `Bridge`. -/
partial def Ty.show (t : Ty) (qualify : Bool := false) : String :=
  match t with
  | .int => "Int" | .bool => "Bool" | .string => "String"
  | .list t => s!"List {t.showArg qualify}"
  | .fn (.fn a b) c => s!"({(Ty.fn a b).show qualify}) → {c.show qualify}"
  | .fn a b => s!"{a.show qualify} → {b.show qualify}"
  | .var x => x
  | .record x args => " ".intercalate (x :: args.map (·.showArg qualify))
  | .bridged x args => " ".intercalate ((if qualify then s!"Bridge.{x}" else x) :: args.map (·.showArg qualify))

/-- As the argument of a type. -/
partial def Ty.showArg (t : Ty) (qualify : Bool := false) : String := match t with
  | .list _ | .record _ (_ :: _) | .bridged _ (_ :: _) | .fn .. => s!"({t.show qualify})"
  | t => t.show qualify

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
  leanTypes : List CheckedLeanType := []
  bridged : List CheckedBridged := []
  predicates : List CheckedPredicate := []
  routines : List CheckedRoutine := []
  records : List CheckedRecord := []
/-- The conjuncts of `p`, which is `a ∧ b ∧ ...`. -/
partial def Pure.conjuncts : Pure → List Pure
  | .bin .and a b => a.conjuncts ++ b.conjuncts
  | p => [p]

/-- What comes after this step: the rest of the body, or one for each branch. -/
def Core.next : Core → List Core
  | .ret .. | .omitted .. => []
  | .call _ _ _ _ k | .letIn _ _ k | .assert _ k | .make _ _ _ _ _ k => [k]
  | .ite _ a b | .cases _ a _ _ b | .join _ _ a b => [a, b]

/-- Every step of the body, each before those that come after it. A traversal that collects
something from each step can look at these one at a time. -/
partial def Core.steps (c : Core) : List Core := c :: c.next.flatMap steps

/-- The expressions in this step, not counting those in the steps after it. -/
def Core.pures : Core → List Pure
  | .ret _ p | .letIn _ p _ => [p]
  | .call _ _ _ args _ | .make _ _ _ _ args _ => args
  | .assert p _ => p.prop :: p.duties.map (·.prop)
  | .ite c .. | .cases c .. => [c]
  | .omitted .. | .join .. => []

def Spec.pures (s : Spec) : List Pure := s.prop :: s.duties.map (·.prop)

/-- The routines that are values somewhere in a routine: in its contract, its laws or its body. -/
def CheckedRoutine.valueRoutines (r : CheckedRoutine) : List (String × Ty) :=
  ((r.sig.requires ++ r.sig.ensures ++ r.laws).flatMap (·.pures) ++ r.body.steps.flatMap (·.pures)).flatMap
    (·.valueRoutines)

/-- The routines that are arguments of others. -/
def Core.passed (c : Core) : List String :=
  c.steps.flatMap fun | .call _ _ _ args _ => args.flatMap (·.routines) | _ => []

end Leafel
