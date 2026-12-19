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
  | .fn ps r => ps.flatMap vars ++ r.vars
  | .var x => [x]

/-- Replace type parameters. -/
partial def Ty.inst (τ : Types) : Ty → Ty
  | .var x => (τ.lookup x).getD (.var x)
  | .list t => .list (t.inst τ)
  | .fn ps r => .fn (ps.map (inst τ)) (r.inst τ)
  | .record r args => .record r (args.map (inst τ))
  | .bridged r args => .bridged r (args.map (inst τ))
  | t => t

/-- Find out what the type parameters in `pattern` stand for if it is to be `t`. -/
partial def Ty.unify (τ : Types) (pattern t : Ty) : Option Types :=
  match pattern, t with
  | .var x, t => match τ.lookup x with
    | some u => if u == t then some τ else none
    | none => some ((x, t) :: τ)
  | .list a, .list b => unify τ a b
  | .fn ps r, .fn qs u =>
    if ps.length != qs.length then none else do unify (← (ps.zip qs).foldlM (fun τ (a, b) => unify τ a b) τ) r u
  | .record r as, .record r' bs | .bridged r as, .bridged r' bs =>
    if r != r' || as.length != bs.length then none else (as.zip bs).foldlM (fun τ (a, b) => unify τ a b) τ
  | a, b => if a == b then some τ else none

/-- The records that a type mentions. -/
partial def Ty.records : Ty → List String
  | .record r args => r :: args.flatMap records
  | .bridged _ args => args.flatMap records
  | .list t => t.records
  | .fn ps r => ps.flatMap records ++ r.records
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

/-- A case of a checked `match`: the form, its parts with their types, and what the case is. -/
structure Case (α : Type) where
  ctor : String
  vars : List (String × Ty)
  body : α
  deriving Inhabited, BEq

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
  /-- A `match`, with a case for each form that `xs` can take, in the order of `Ty.ctors`.
  One from a contract, law or predicate is `named`: theorems write it with the type's
  `cases'`, since Lean doesn't see that two `match`es made at different types agree. -/
  | cases (xs : Pure) (arms : List (Case Pure)) (named : Bool := false)
  /-- Some value, where it doesn't matter which: for a case that can't happen. -/
  | default (ty : Ty)
  /-- A routine as a function. Other functions are variables. -/
  | routine (f : String) (ty : Ty)
  /-- A function from Lean as a value, in contracts, laws, invariants and predicates. Lean
  has to be told the type of one that is `generic`. -/
  | leanFn (f : String) (ty : Ty) (generic : Bool)
  /-- The value of a function. In contracts and laws, every routine is a function. -/
  | app (f : Pure) (result : Ty) (args : List Pure) (pos : Pos := ⟨0, 0⟩)
  | holds (predicate : String) (args : List Pure)
  /-- For all types: the type parameters of a law. -/
  | forallTypes (names : List String) (body : Pure)
  /-- A new record, with what its type parameters stand for, and its fields in the order
  they were declared. For a variant type, `ctor` is its form. -/
  | make (record : String) (ctor : Option String) (types : List Ty) (fields : List Pure)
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
  | .list _ es | .holds _ es | .make _ _ _ es | .bridged _ es _ => es
  | .bin _ a b => [a, b]
  | .not a | .neg a | .length a | .value a | .forallTypes _ a | .field a .. | .valid a | .lam _ a => [a]
  | .ite c a b => [c, a, b]
  | .cases xs arms _ => xs :: arms.map (·.body)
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
  | .cases xs arms n => .cases (f xs) (arms.map fun a => { a with body := f a.body }) n
  | .app g t args pos => .app (f g) t (args.map f) pos
  | .holds p args => .holds p (args.map f)
  | .forallTypes xs body => .forallTypes xs (f body)
  | .make r c ts es => .make r c ts (es.map f)
  | .field e r n t => .field (f e) r n t
  | .valid e => .valid (f e)
  | .bridged p args t => .bridged p (args.map f) t
  | .lam xs body => .lam xs (f body)
  | .allows g args => .allows (f g) (args.map f)
  | e => e

/-- This expression and every one inside it, each before those inside it. -/
partial def Pure.subterms (e : Pure) : List Pure := e :: e.children.flatMap subterms

partial def Pure.ty : Pure → Ty
  | var _ t | routine _ t | default t | leanFn _ t _ => t
  | int _ | neg _ | length _ => .int
  | bool _ | not _ | quant .. | value _ | holds .. | forallTypes .. | valid _ | bridged _ _ none | allows .. => .bool
  | bridged _ _ (some t) => t
  | lam xs _ => .fn (xs.map (·.2)) .bool
  | app _ t .. => t
  | make r _ ts _ => .record r ts
  | field _ _ _ t => t
  | cases _ arms _ => match arms with | a :: _ => a.body.ty | [] => .bool
  | string _ => .string
  | list t _ => .list t
  | ite _ a _ => a.ty
  | bin op a b => match op with
    | .add | .sub | .mul | .div | .mod => .int
    | .append => a.ty
    | .cons => b.ty
    | _ => .bool

/-- The value of type `t` of the form `ctor`, with these parts. -/
def Ty.ctorValue (t : Ty) (ctor : String) (parts : List Pure) : Pure :=
  match t, ctor, parts with
  | .list _, "cons", [x, rest] => .bin .cons x rest
  | .list e, _, _ => .list e []
  | .record r ts, c, parts => .make r (some c) ts parts
  | t, _, _ => .default t

/-- Replace type parameters. The cases are those that hold a type. -/
partial def Pure.instTypes (τ : Types) : Pure → Pure
  | var x t => var x (t.inst τ)
  | routine f t => routine f (t.inst τ)
  | leanFn f t g => leanFn f (t.inst τ) g
  | default t => default (t.inst τ)
  | list t es => list (t.inst τ) (es.map (instTypes τ))
  | app f t args pos => app (f.instTypes τ) (t.inst τ) (args.map (instTypes τ)) pos
  | forallTypes xs body => forallTypes xs (body.instTypes (τ.filter (!xs.contains ·.1)))
  | quant all x over body =>
    quant all x (match over with | .inl t => .inl (t.inst τ) | .inr xs => .inr (xs.instTypes τ)) (body.instTypes τ)
  | make r c ts es => make r c (ts.map (·.inst τ)) (es.map (instTypes τ))
  | field e r f t => field (e.instTypes τ) r f (t.inst τ)
  | bridged p args t => bridged p (args.map (instTypes τ)) (t.map (·.inst τ))
  | lam xs body => lam (xs.map fun (x, t) => (x, t.inst τ)) (body.instTypes τ)
  | cases xs arms n => (cases (xs.instTypes τ) · n) <| arms.map fun a =>
    { a with vars := a.vars.map fun (x, t) => (x, t.inst τ), body := a.body.instTypes τ }
  | e => e.mapChildren (instTypes τ)

partial def Pure.mentions (x : String) : Pure → Bool
  | var y _ | routine y _ => x == y
  | quant _ y over body =>
    (match over with | .inl _ => false | .inr xs => xs.mentions x) || (x != y && body.mentions x)
  | cases xs arms _ => xs.mentions x || arms.any fun a => !a.vars.any (·.1 == x) && a.body.mentions x
  | lam xs body => !xs.any (·.1 == x) && body.mentions x
  | e => e.children.any (mentions x)

/-- The first type from Lean that this type mentions. -/
partial def Ty.leanName : Ty → Option String
  | .bridged x _ => some x
  | .record _ args => args.findSome? leanName
  | .list t => t.leanName
  | .fn ps r => ps.findSome? leanName <|> r.leanName
  | _ => none

/-- Does this type mention a type from Lean? -/
def Ty.fromLean (t : Ty) : Bool := t.leanName.isSome

/-- Does a value of this type hold a function? `fns` are the records that do. -/
partial def Ty.holdsFn (fns : List String) : Ty → Bool
  | .fn .. => true
  | .list t => t.holdsFn fns
  | .record r args => fns.contains r || args.any (holdsFn fns)
  | .bridged _ args => args.any (holdsFn fns)
  | _ => false

/-- Might values of this type have no test for equality? Functions have none. `fns` are the
records that hold functions. -/
def Ty.opaque (fns : List String) (t : Ty) : Bool := !t.vars.isEmpty || t.fromLean || t.holdsFn fns

/-- Does this compare values of a type that might not have a test for equality? Comparing a
list with `[]` doesn't need one. -/
def Pure.needsEquality (fns : List String) (op : Op) (a b : Pure) : Bool :=
  match op with
  | .eq | .ne | .same | .notSame => a.ty.opaque fns && !(a matches .list _ []) && !(b matches .list _ [])
  | .mem => a.ty.opaque fns
  | _ => false

/-- Can Lean decide whether this is true? Or, if it isn't a `Bool`, can it be a value? `fns`
are the records that hold functions. -/
partial def Pure.decidable (fns : List String) : Pure → Bool
  | .bin op a b => a.decidable fns && b.decidable fns && !Pure.needsEquality fns op a b
  | .valid _ | .quant _ _ (.inl _) _ | .holds .. | .forallTypes .. | .bridged _ _ none | .lam .. | .allows .. => false
  -- A domain is never a value, but it is only ever an argument of something from Lean.
  | .bridged _ args (some _) => args.all fun a => a matches .lam .. || a.decidable fns
  | e => e.children.all (decidable fns)

/-- The routines that are mentioned, whether or not they are called. -/
def Pure.routines (e : Pure) : List String :=
  e.subterms.filterMap fun | routine f _ => some f | _ => none

/-- The variable that a function is, or is a field of, as in `o.le`. -/
partial def Pure.root : Pure → Option String
  | var x _ => some x
  | field e .. => e.root
  | _ => none

/-- The name of a function that isn't a routine, in messages and in the names of theorems:
`le` for `o.le`. -/
def Pure.fnName : Pure → String
  | var x _ | field _ _ x _ => x
  | _ => "f"

/-- The variables that are called as functions, or said to be defined somewhere, or that such
functions are fields of. A function that is neither counts as `""`. -/
def Pure.calledVars (e : Pure) : List String :=
  e.subterms.filterMap fun
    | app (routine ..) .. => none
    | app f .. | allows f _ => some (f.root.getD "")
    | _ => none

/-- Does this use something defined in Lean? -/
def Pure.usesLean (e : Pure) : Bool := e.subterms.any (· matches .bridged .. | .leanFn ..)

/-- Does this depend on a routine, or on what a function returns? Something defined in Lean
counts, since a routine's code can't see it. -/
def Pure.calls (p : Pure) : Bool := !p.routines.isEmpty || !p.calledVars.isEmpty || p.usesLean

/-- Can `leafel eval` test this contract? A function it calls might fail, or never return. -/
def Pure.testable (fns : List String) (p : Pure) : Bool := p.decidable fns && !p.calls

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

/-- The parameters and the result of a function. -/
def Ty.uncurry : Ty → List Ty × Ty
  | .fn ps r => (ps, r)
  | t => ([], t)

/-- Does a value of this type contain records? A value of a type from Lean may, through its
type arguments. A function doesn't, even if it takes or returns them. -/
def Ty.hasRecord : Ty → Bool
  | .record _ _ => true
  | .list t => t.hasRecord
  | .bridged _ args => args.attach.any fun ⟨a, _⟩ => a.hasRecord
  | _ => false

/-- `f args`. A function from Lean is applied as Lean defines it. -/
def Pure.applied (f : Pure) (result : Ty) (args : List Pure) (pos : Pos := ⟨0, 0⟩) : Pure :=
  match f with
  | leanFn g _ _ => bridged g args (some result)
  | f => app f result args pos

/-- `allows f args`. A function from Lean is defined wherever its result is valid. -/
def Pure.allowing (f : Pure) (args : List Pure) : Pure :=
  match f with
  | leanFn g ty _ =>
    let t := ty.uncurry.2
    if t.hasRecord || !t.vars.isEmpty then valid (bridged g args (some t)) else bool true
  | f => allows f args

/-- Replace variables, renaming bound variables that would capture. A function from Lean
put in place of one is applied as Lean defines it. -/
partial def Pure.subst (σ : List (String × Pure)) : Pure → Pure
  | var x t => match σ.lookup x with
    | some (var y t) => var y t
    | some e => if e.ty == .bool then value e else e
    | none => var x t
  | app f t args pos => (f.subst σ).applied t (args.map (subst σ)) pos
  | allows f args => (f.subst σ).allowing (args.map (subst σ))
  | cases xs arms n =>
    (cases (xs.subst σ) · n) <| arms.map fun a =>
      let names := a.vars.map (·.1)
      let ys := a.vars.foldl (init := []) fun ys (x, _) => ys ++ [fresh names ys a.body x]
      { a with vars := ys.zip (a.vars.map (·.2)),
               body := a.body.subst (((a.vars.zip ys).reverse.map fun ((x, t), y) => (x, var y t)) ++ σ) }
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
def Signature.ty (sig : Signature) : Ty := .fn (sig.params.map (·.2)) sig.result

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
  /-- Does it use itself, on a part of a parameter that a `match` takes apart? Then it is never
  written out in place of its uses. -/
  recursive : Bool := false
  deriving Inhabited

/-- A form of a variant type: its constructor, its fields, and its invariant, which is about
the fields, as variables named after them. -/
structure CheckedCtor where
  name : String
  fields : List (String × Ty)
  invariant : List Spec
  deriving Inhabited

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
  /-- Where its invariants were checked, which may be after routines and predicates that
  use its fields or forms: as for `after` and `index`. -/
  invariantAfter : Nat := 0
  invariantIndex : Nat := 0
  /-- Does it hold a function, in a field or in a record inside it? Then it has no test for
  equality. -/
  holdsFn : Bool := false
  /-- For a variant type, its forms. It then has no `fields` and no `invariant` of its own. -/
  ctors : List CheckedCtor := []
  /-- Is this built in, as `Option` is? Then Lean has it already. -/
  builtin : Bool := false
  /-- Does a form of this variant type contain the type itself, as `Node (left : Tree T) ...`
  does? Then its validity is a recursive definition. -/
  recursive : Bool := false
  deriving Inhabited

/-- `Option T`, with the forms `None` and `Some`, which every module has. It is Lean's `Option`. -/
def optionRecord : CheckedRecord :=
  { name := "Option", types := ["T"], fields := [], invariant := [], after := 0, builtin := true,
    ctors := [{ name := "None", fields := [], invariant := [] }, { name := "Some", fields := [("value", .var "T")], invariant := [] }] }

/-- The name of the form `c` of the type `r` in Lean. Lean's `Option` has `none` and `some`. -/
def leanCtor (r c : String) : String := if r == "Option" then s!"Option.{c.decapitalize}" else s!"{r}.{c}"

/-- Is this a variant type, rather than a record? -/
def CheckedRecord.isVariant (rd : CheckedRecord) : Bool := !rd.ctors.isEmpty

/-- The forms of a type: those of a variant type, or the record itself as its only form. -/
def CheckedRecord.forms (rd : CheckedRecord) : List CheckedCtor :=
  if rd.isVariant then rd.ctors else [{ name := rd.name, fields := rd.fields, invariant := rd.invariant }]

/-- The forms that a value of this type can take, which a `match` has cases for: each with
its parts, named as they are when the source doesn't name them, and their types. -/
def Ty.ctors (recs : List CheckedRecord) : Ty → List (String × List (String × Ty))
  | .list t => [("nil", []), ("cons", [("x", t), ("rest", .list t)])]
  | .record r args => match recs.find? (·.name == r) with
    | some rd => if rd.isVariant then rd.ctors.map fun c => (c.name, c.fields.map fun (f, t) => (f, t.inst (rd.types.zip args)))
      else []
    | none => []
  | _ => []

/-- The records that hold functions. -/
def fnRecords (recs : List CheckedRecord) : List String := (recs.filter (·.holdsFn)).map (·.name)

/-- A name based on `x` that `e` doesn't mention. -/
partial def Pure.freshFor (e : Pure) (x : String) : String :=
  if e.mentions x then e.freshFor (x ++ "'") else x


/-- The type parameters, except those in the types of functions. Every function is valid,
so only these can make a value invalid. -/
partial def Ty.dataVars : Ty → List String
  | .record _ args | .bridged _ args => args.flatMap dataVars
  | .list t => t.dataVars
  | .var x => [x]
  | _ => []

mutual

/-- The type, as the source writes it, or with `qualify` as Lean does: a type from Lean is
then in the namespace `Bridge`. -/
partial def Ty.show (t : Ty) (qualify : Bool := false) : String :=
  match t with
  | .int => "Int" | .bool => "Bool" | .string => "String"
  | .list t => s!"List {t.showArg qualify}"
  | .fn ps r =>
    let part (t : Ty) := if t matches .fn .. then s!"({t.show qualify})" else t.show qualify
    " → ".intercalate ((ps ++ [r]).map part)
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
  /-- A `match`, with a case for each form that `xs` can take, in the order of `Ty.ctors`. -/
  | cases (xs : Pure) (arms : List (Case Core))
  /-- The case `ctor` of a value of type `of`, which was left out of the `match` at `pos`
  because it can't happen. `ty` is the type of the `match`. -/
  | omitted (pos : Pos) (of : Ty) (ctor : String) (ty : Ty)
  /-- `let x ← m`, where `m` branches. -/
  | join (x : String) (ty : Ty) (m k : Core)
  /-- `let x := R { ... }`, which has to satisfy the invariant of `R`. `types` are what the
  type parameters of `R` stand for. For a variant type, `ctor` is the form, as in
  `let x := Circle 3`, which has to satisfy the invariant of the form. -/
  | make (pos : Pos) (x : String) (record : String) (ctor : Option String) (types : List Ty) (fields : List Pure) (k : Core)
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
  | .call _ _ _ _ k | .letIn _ _ k | .assert _ k | .make _ _ _ _ _ _ k => [k]
  | .ite _ a b | .join _ _ a b => [a, b]
  | .cases _ arms => arms.map (·.body)

/-- Every step of the body, each before those that come after it. A traversal that collects
something from each step can look at these one at a time. -/
partial def Core.steps (c : Core) : List Core := c :: c.next.flatMap steps

/-- The expressions in this step, not counting those in the steps after it. -/
def Core.pures : Core → List Pure
  | .ret _ p | .letIn _ p _ => [p]
  | .call _ _ _ args _ | .make _ _ _ _ _ args _ => args
  | .assert p _ => p.prop :: p.duties.map (·.prop)
  | .ite c .. | .cases c .. => [c]
  | .omitted .. | .join .. => []

def Spec.pures (s : Spec) : List Pure := s.prop :: s.duties.map (·.prop)

/-- The routines that are values somewhere in a routine: in its contract, its laws or its body. -/
def CheckedRoutine.valueRoutines (r : CheckedRoutine) : List (String × Ty) :=
  ((r.sig.requires ++ r.sig.ensures ++ r.laws).flatMap (·.pures) ++ r.body.steps.flatMap (·.pures)).flatMap
    (·.valueRoutines)

/-- The routines that are values in a body, such as arguments of others, or elements of a list. -/
def Core.passed (c : Core) : List String :=
  (c.steps.flatMap (·.pures)).flatMap fun p => p.valueRoutines.map (·.1)

end Leafel
