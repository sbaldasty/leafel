import Translator.Validity

/-! Printing checked expressions and types as Lean. -/

namespace Leafel

/-- The routines that are values somewhere in a module, rather than called, and their types
there. -/
def valueRoutines (records : List CheckedRecord) (routines : List CheckedRoutine) : List (String × Ty) :=
  (routines.flatMap (·.valueRoutines) ++
    records.flatMap fun rd => rd.invariant.flatMap fun c => c.pures.flatMap (·.valueRoutines)).eraseDups

/-- What the generator works from: the module, and everything declared in it. -/
structure Gen where
  module : String
  records : List CheckedRecord
  routines : List CheckedRoutine
  predicates : List CheckedPredicate := []
  /-- The routines that are values somewhere, as arguments, and their types there. -/
  valuedAt : List (String × Ty) := valueRoutines records routines
  /-- The routines that are values somewhere. Theorems know them as values. -/
  valued : List String := (valuedAt.map (·.1)).eraseDups

/-- The record named `r`. The checker has made sure that there is one. -/
def Gen.record (gen : Gen) (r : String) : CheckedRecord :=
  match gen.records.find? (·.name == r) with
  | some rd => rd
  | none => panic! s!"there is no record named {r}"

/-- Can a value of this type be invalid? -/
def Gen.canBeInvalid (gen : Gen) (t : Ty) : Bool := t.canBeInvalid gen.records

/-- The routine named `f`. The checker has made sure that there is one. -/
def Gen.routine (gen : Gen) (f : String) : CheckedRoutine :=
  match gen.routines.find? (·.sig.name == f) with
  | some r => r
  | none => panic! s!"there is no routine named {f}"

def Op.lean : Op → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%" | .append => "++"
  | .cons => "::" | .eq => "=" | .ne => "≠" | .lt => "<" | .le => "≤" | .gt => ">" | .ge => "≥"
  | .same => "=" | .notSame => "≠"
  | .mem => "∈" | .and => "∧" | .or => "∨" | .imp => "→"

/-- Lean's precedences: of the operator, and required of each operand. -/
private def Op.prec : Op → Nat × Nat × Nat
  | .imp => (25, 26, 25) | .or => (30, 31, 30) | .and => (35, 36, 35)
  | .eq | .ne | .same | .notSame | .lt | .le | .gt | .ge | .mem => (50, 51, 51)
  | .append => (65, 65, 66) | .cons => (67, 68, 67)
  | .add | .sub => (65, 65, 66) | .mul | .div | .mod => (70, 70, 71)

mutual

/-- The type, as Lean writes it. A function is a value, `Leafel.Fn1`, `Leafel.Fn2`, ... -/
partial def Ty.lean (t : Ty) : String :=
  match t with
  | .fn params result =>
    " ".intercalate (s!"Leafel.Fn{params.length}" :: (params ++ [result]).map (·.leanArg))
  | .list t => s!"List {t.leanArg}"
  | .record x args => " ".intercalate (x :: args.map (·.leanArg))
  | .bridged x args => " ".intercalate (s!"Bridge.{x}" :: args.map (·.leanArg))
  | t => t.show

/-- As the argument of a type. -/
partial def Ty.leanArg (t : Ty) : String :=
  match t with
  | .list _ | .record _ (_ :: _) | .bridged _ (_ :: _) | .fn .. => s!"({t.lean})"
  | t => t.lean

end

/-- The case `ctor` of a `match` on a value of type `t`, as Lean writes it, with `vars` as the
names of the parts. -/
def Ty.leanPattern (t : Ty) (ctor : String) (vars : List String) : String :=
  match t with
  | .record r _ => " ".intercalate (leanCtor r ctor :: vars)
  | _ => t.pattern ctor vars

/-- The routine `g`, of type `t`, as a value. -/
def fnValue (g : String) (t : Ty) : String := s!"(Leafel.Fn{t.uncurry.1.length}.mk {g})"

/-- The type of a routine as a function: the arrows between its parameters are Lean's, and
functions among them are values. -/
def Ty.signatureLean (t : Ty) : String :=
  let (params, result) := t.uncurry
  " → ".intercalate ((params ++ [result]).map (·.lean))

/-- The function from Lean `g`, of type `t`, as Lean has it. Lean must be told the type of
one that is `generic`. -/
def leanFnLean (g : String) (t : Ty) (generic : Bool) : String :=
  if generic then s!"(Bridge.{g} : {t.signatureLean})" else s!"Bridge.{g}"

/-! ## Text

Helpers for writing Lean. Their names are generic, so they live in `Leafel.Text`, which only
the generator opens. -/

namespace Text

def paren (need : Bool) (s : String) : String := if need then s!"({s})" else s

/-- Bind types in a theorem. They have values, as every Leafel type does, and some meaning
of which values are valid. -/
def typeBinder (xs : List String) : String :=
  " ".intercalate (xs.map fun x => s!"({x} : Type) [Nonempty {x}] [Leafel.Valid {x}]")

/-- Declare type parameters. Lean works out what they stand for. -/
def typeBinders (types : List String) : List String := types.map fun x => s!"\{{x} : Type}"

/-- The type parameters as functions in theorems see them. -/
def implicitTypes (types : List String) : List String :=
  typeBinders types ++ types.map fun x => s!"[Nonempty {x}]"

def binders (xs : List (String × Ty)) : String :=
  " ".intercalate (xs.map fun (x, t) => s!"({x} : {t.lean})")

def indent (lines : Array String) : Array String := lines.map ("  " ++ ·)

def bullet (lines : Array String) : Array String :=
  lines.mapIdx fun i l => (if i == 0 then "· " else "  ") ++ l

def applied (f : String) (args : List String) : String := " ".intercalate (f :: args)

def lines (ls : Array String) : String := "\n".intercalate ls.toList

end Text

open Text

/-- Will Lean see that this integer expression is an `Int` and not a `Nat`?
Bare numerals don't say, and `1 - 2` means something else in `Nat`. -/
private partial def Pure.anchored : Pure → Bool
  | .int _ => false
  | .neg a => a.anchored
  | .bin .add a b | .bin .sub a b | .bin .mul a b | .bin .div a b | .bin .mod a b =>
    a.anchored || b.anchored
  | _ => true

/-- The function that takes a value of type `t` apart, with an argument for each form. -/
def Ty.casesFn : Ty → String
  | .list _ => "List.cases'"
  | .record r _ => s!"{r}.cases'"
  | _ => "cases'"

mutual

/-- A `match` from a contract, law or predicate, with the function that takes the value apart:
the case of each form is its value, or a `fun` of its parts. -/
partial def Pure.named (xs : Pure) (arms : List (Case Pure)) (prop : Bool) : String :=
  let body (a : Case Pure) := if prop then a.body.prop else a.body.term
  let arm (a : Case Pure) := if a.vars.isEmpty then s!"({body a})" else
    s!"(fun {" ".intercalate (a.vars.map (·.1))} => {body a})"
  " ".intercalate (xs.ty.casesFn :: xs.term 1024 :: arms.map arm)

/-- Print as a Lean value. A `Bool` comes out as a `Bool`. -/
partial def Pure.term (prec : Nat := 0) (e : Pure) : String :=
  match e with
  | .var x _ | .routine x _ => x
  | .leanFn g t generic => s!"(Leafel.Fn{t.uncurry.1.length}.ofFun {leanFnLean g t generic})"
  | .int n => toString n
  | .bool b => toString b
  | .string s => s.quote
  | .list t es => s!"([{", ".intercalate (es.map fun e => e.term)}] : {(Ty.list t).lean})"
  | .neg a => paren (prec > 75) s!"-{a.term 76}"
  | .value a => a.term prec
  | .default t => s!"(Leafel.arbitrary : {t.lean})"
  | .length a => s!"({a.term 1024}.length : Int)"
  | .ite c a b => s!"(if {c.prop} then {a.term} else {b.term} : {a.ty.lean})"
  | .cases xs arms true => s!"({Pure.named xs arms false} : {e.ty.lean})"
  | .cases xs arms false =>
    let cases := arms.map fun a => s!" | {xs.ty.leanPattern a.ctor (a.vars.map (·.1))} => {a.body.term}"
    s!"(match {xs.term} with{String.join cases} : {e.ty.lean})"
  -- The arguments have to say what their types are, in case the routine is generic.
  | .app f _ args _ => paren (prec > 1023) (" ".intercalate (f.term 1024 :: args.map fun a =>
    if f matches .routine .. then a.typed 1024 else a.term 1024))
  | .bin .cons a b => paren (prec > 67) s!"{a.typed 68} :: {b.term 67}"
  | .bin op a b =>
    if e.ty == .bool then s!"decide ({e.prop})" |> paren (prec > 1023) else
    let (p, l, r) := op.prec
    paren (prec > p) s!"{a.term l} {op.lean} {b.term r}"
  | .not _ | .quant .. | .holds .. | .forallTypes .. | .valid _ | .bridged _ _ none | .allows .. =>
    paren (prec > 1023) s!"decide ({e.prop})"
  -- Something from Lean has a namespace of its own, as predicates do.
  | .bridged f args (some _) => paren (prec > 1023) (" ".intercalate (s!"Bridge.{f}" :: args.map (·.bridgedArg)))
  | .lam xs body => s!"(fun {binders xs} => {body.prop})"
  | .make r c ts es =>
    let made := " ".intercalate ((match c with | some c => leanCtor r c | none => s!"{r}.mk") :: es.map (·.term 1024))
    -- Lean can't always tell the type parameters from the fields, as with `1` or `[]`.
    if ts.isEmpty then paren (prec > 1023) made else s!"({made} : {(Ty.record r ts).lean})"
  | .field a _ f _ => s!"{a.term 1024}.{f}"

/-- Print an argument of something from Lean. Lean takes a function as a function, not as a
value; its domain, a `lam`, already is one. -/
partial def Pure.bridgedArg (e : Pure) : String :=
  match e with
  | .leanFn g t generic => leanFnLean g t generic
  | .lam .. => e.term 1024
  | e => if e.ty matches .fn .. then s!"(⇑{e.term 1024})" else e.typed 1024

/-- Print a value where Lean can't tell its type from the context. -/
partial def Pure.typed (prec : Nat) (e : Pure) : String :=
  if e.anchored then e.term prec else s!"({e.term} : Int)"

/-- Print a `Bool` expression as a Lean proposition. -/
partial def Pure.prop (prec : Nat := 0) (e : Pure) : String :=
  match e with
  | .bool b => if b then "True" else "False"
  | .not a => paren (prec > 1023) s!"¬{a.prop 1024}"
  -- Predicates have a namespace of their own, because a law may share a predicate's name.
  | .holds p args => paren (prec > 1023) (" ".intercalate (s!"Predicate.{p}" :: args.map (·.typed 1024)))
  | .bridged f args none => paren (prec > 1023) (" ".intercalate (s!"Bridge.{f}" :: args.map (·.bridgedArg)))
  | .forallTypes xs body => paren (prec > 0) s!"∀ {typeBinder xs}, {body.prop}"
  | .cases xs arms true => s!"({Pure.named xs arms true} : Prop)"
  | .cases xs arms false =>
    let cases := arms.map fun a => s!" | {xs.ty.leanPattern a.ctor (a.vars.map (·.1))} => {a.body.prop}"
    -- Every copy of it must be the same, whatever hypotheses mention `xs`.
    s!"(match (generalizing := false) {xs.term} with{String.join cases} : Prop)"
  | .valid a => paren (prec > 1023) s!"Leafel.valid {a.term 1024}"
  | .allows f args => paren (prec > 1023) (" ".intercalate (s!"{f.term 1024}.allows" :: args.map (·.typed 1024)))
  | .quant all x over body =>
    let range := match over with
      | .inl t => s!" : {t.lean}"
      | .inr xs => s!" ∈ {xs.term 51}"
    paren (prec > 0) s!"{if all then "∀" else "∃"} {x}{range}, {body.prop}"
  | .bin op a b =>
    let (p, l, r) := op.prec
    match op with
    | .and | .or | .imp => paren (prec > p) s!"{a.prop l} {op.lean} {b.prop r}"
    | .eq | .ne =>
      if a.ty == .bool then
        let iff := s!"({a.prop 21} ↔ {b.prop 21})"
        if op == .eq then iff else paren (prec > 1023) s!"¬{iff}"
      else if b matches .list _ [] && !(a matches .list ..) then paren (prec > p) s!"{a.term l} {op.lean} []"
      else paren (prec > p) s!"{if b.anchored then a.term l else a.typed l} {op.lean} {b.term r}"
    | .mem => paren (prec > p) s!"{a.typed l} {op.lean} {b.term r}"
    | _ => paren (prec > p) s!"{if b.anchored then a.term l else a.typed l} {op.lean} {b.term r}"
  | e => paren (prec > 50) s!"{e.term 51} = true"

end

end Leafel
