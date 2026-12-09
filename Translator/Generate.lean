import Translator.Check

/-! Generating Lean. Each source module `Demo` becomes three files:

* `Generated/Demo/Code.lean`: the program. It contains no proofs.
* `Generated/Demo/Theorems.lean`: the statements to be proved, and nothing else.
* `Generated/Demo/Soundness.lean`: proofs that the small theorems about each
  routine add up to the correctness of its code, and that its laws hold of the code.
  Lean checks these, so a mistake in how this file chooses the theorems can't make a
  wrong program look verified.

The output depends only on the source text and never on line numbers, so that
moving code around doesn't change it. -/

namespace Leafel

/-! ## Printing expressions -/

private def Op.lean : Op → String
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

def Ty.lean (t : Ty) : String := t.show

/-- Will Lean see that this integer expression is an `Int` and not a `Nat`?
Bare numerals don't say, and `1 - 2` means something else in `Nat`. -/
private partial def Pure.anchored : Pure → Bool
  | .int _ => false
  | .neg a => a.anchored
  | .bin .add a b | .bin .sub a b | .bin .mul a b | .bin .div a b | .bin .mod a b =>
    a.anchored || b.anchored
  | _ => true

private def paren (need : Bool) (s : String) : String := if need then s!"({s})" else s

/-- Bind types in a theorem. They have values, as every Leafel type does. -/
def typeBinder (xs : List String) : String := " ".intercalate (xs.map fun x => s!"({x} : Type) [Nonempty {x}]")

mutual

/-- Print as a Lean value. A `Bool` comes out as a `Bool`. -/
partial def Pure.term (prec : Nat := 0) (e : Pure) : String :=
  match e with
  | .var x _ | .routine x _ => x
  | .int n => toString n
  | .bool b => toString b
  | .string s => s.quote
  | .list t es => s!"([{", ".intercalate (es.map fun e => e.term)}] : List {paren (t matches .list _) t.lean})"
  | .neg a => paren (prec > 75) s!"-{a.term 76}"
  | .value a => a.term prec
  | .default t => s!"(Leafel.arbitrary : {t.lean})"
  | .length a => s!"({a.term 1024}.length : Int)"
  | .ite c a b => s!"(if {c.prop} then {a.term} else {b.term} : {a.ty.lean})"
  | .cases xs a h t b => s!"(match {xs.term} with | [] => {a.term} | {h} :: {t} => {b.term} : {a.ty.lean})"
  -- The arguments have to say what their types are, in case the routine is generic.
  | .app f _ args _ => paren (prec > 1023) (" ".intercalate (f.term 1024 :: args.map fun a =>
    if f matches .routine .. then a.typed 1024 else a.term 1024))
  | .bin .cons a b => paren (prec > 67) s!"{a.typed 68} :: {b.term 67}"
  | .bin op a b =>
    if e.ty == .bool then s!"decide ({e.prop})" |> paren (prec > 1023) else
    let (p, l, r) := op.prec
    paren (prec > p) s!"{a.term l} {op.lean} {b.term r}"
  | .not _ | .quant .. | .holds .. | .forallTypes .. => paren (prec > 1023) s!"decide ({e.prop})"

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
  | .forallTypes xs body => paren (prec > 0) s!"∀ {typeBinder xs}, {body.prop}"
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

/-- Declare type parameters. Lean works out what they stand for. -/
private def typeBinders (types : List String) : List String := types.map fun x => s!"\{{x} : Type}"

/-- The type parameters as functions in theorems see them. -/
private def implicitTypes (types : List String) : List String :=
  typeBinders types ++ types.map fun x => s!"[Nonempty {x}]"

private def binders (xs : List (String × Ty)) : String :=
  " ".intercalate (xs.map fun (x, t) => s!"({x} : {t.lean})")

private def indent (lines : Array String) : Array String := lines.map ("  " ++ ·)

private def bullet (lines : Array String) : Array String :=
  lines.mapIdx fun i l => (if i == 0 then "· " else "  ") ++ l

private def applied (f : String) (args : List String) : String := " ".intercalate (f :: args)

/-! ## Code -/

private def Callee.code : Callee → String
  | .routine sig => sig.name
  | .param f .. => f
  | .div => "Leafel.div"
  | .mod => "Leafel.mod"

/-- Does this do nothing but return `x`? Then the step before it is the last. -/
private def Core.returns (x : String) : Core → Bool
  | .ret _ (.var y _) => x == y
  | .assert _ k => k.returns x
  | _ => false

private def runTy (t : Ty) : String := s!"Leafel.Run {paren (t matches .list _) t.lean}"

/-- A step that tests a contract, if that is possible. -/
private def testLines (who kind : String) (s : Spec) (σ : List (String × Pure) := []) : Array String :=
  let p := s.prop.subst σ
  if p.testable then #[s!"Leafel.check ({p.prop}) {(s!"{who} {kind} {s.text}").quote}"] else #[]

private def omittedCase (isNil : Bool) : String := if isNil then "[]" else "x :: rest"

/-- The code of `who`. With `test`, it tests its assertions and the contracts of what it
calls. Only `leafel eval` does that, and only for the expression itself. -/
private partial def Core.code (who : String) (test : Bool := false) : Core → Array String
  | .ret _ p => #[s!"pure {p.term 1024}"]
  | .call _ x f args k =>
    -- In a call to a generic routine, the arguments have to say what their types are.
    let generic := match f with | .routine sig => !sig.types.isEmpty | _ => false
    let call := applied f.code (args.map fun a => if generic then a.typed 1024 else a.term 1024)
    let (before, after) : Array String × Array String := match test, f with
      | true, .routine sig =>
        let σ := (sig.params.map fun (p, _) => p).zip args
        (sig.requires.toArray.flatMap (testLines sig.name "requires" · σ),
         sig.ensures.toArray.flatMap (testLines sig.name "ensures" · (("result", .var x sig.result) :: σ)))
      | _, _ => (#[], #[])
    before ++ if !test && k.returns x then #[call] else #[s!"let {x} ← {call}"] ++ after ++ k.code who test
  | .letIn x p k => #[s!"let {x} : {p.ty.lean} := {p.term}"] ++ k.code who test
  | .assert p k => (if test then testLines who "asserts" p else #[]) ++ k.code who test
  | .ite c a b =>
    #[s!"if {c.prop} then do"] ++ indent (a.code who test) ++ #["else do"] ++ indent (b.code who test)
  | .cases xs a h t b =>
    #[s!"match {xs.term} with", "| [] => do"] ++ indent (a.code who test) ++
    #[s!"| {h} :: {t} => do"] ++ indent (b.code who test)
  | .omitted _ isNil _ => #[s!"Leafel.omitted {s!"{who} has no case for {omittedCase isNil}".quote}"]
  | .join x t m k =>
    if !test && k.returns x then m.code who else
    #[s!"let {x} ← (do"] ++ indent (indent (m.code who test)) ++ #[s!"  : {runTy t})"] ++ k.code who test

/-- The type of a parameter in the code, where calling a function may fail. -/
private def codeTy (t : Ty) : String :=
  let (params, result) := t.uncurry
  if params.isEmpty then t.lean else " → ".intercalate (params.map (·.lean) ++ [runTy result])

private def CheckedRoutine.code (r : CheckedRoutine) : Array String :=
  let sig := r.sig
  #[s!"def {applied sig.name (typeBinders sig.typeNames ++ sig.params.map fun (x, t) => s!"({x} : {codeTy t})")} : {runTy sig.result} := do"] ++
  indent (r.body.code sig.name) ++ (if r.recursive then #["partial_fixpoint"] else #[])

/-! ## Theorems -/

inductive Kind where
  | requires | ensures | satisfies | terminates | assert
  deriving BEq

def Kind.show : Kind → String
  | .requires => "requires" | .ensures => "ensures" | .satisfies => "satisfies" | .terminates => "terminates" | .assert => "assert"

/-- One way for a program to reach something that must hold there. -/
structure Path where
  pos : Pos
  /-- What happens at `pos`. -/
  note : String
  premises : List String
  goal : String

/-- Something to prove: that a clause holds on every path that reaches it. There is
one theorem for each clause, so its name doesn't depend on how many paths there are. -/
structure Obligation where
  routine : String
  /-- Name of the statement, without the module. -/
  name : String
  kind : Kind
  pos : Pos
  description : String
  /-- The routine's parameters and `requires`, which every path begins with. -/
  common : List String
  paths : Array Path

/-- What is known at a point in a routine. -/
private inductive Known where
  | type (x : String)
  /-- A routine as a function, which may be generic. -/
  | fn (x : String) (types : List String) (t : Ty)
  | var (x : String) (t : Ty)
  | fact (name : String) (prop : String)

/-- Generating theorems, given what they all begin with: the functions, and what is known
about them. -/
private abbrev G := ReaderT (List Known) (StateM (Array Obligation × Nat))

/-- A theorem about one path alone. -/
def Obligation.path (o : Obligation) (p : Path) : Array String :=
  (o.common ++ p.premises).toArray.push p.goal

/-- The lines of the theorem. -/
def Obligation.statement (o : Obligation) : Array String :=
  match o.paths.toList with
  | [p] => o.path p
  | ps => o.common.toArray ++ (ps.zipIdx 1).flatMap fun (p, i) =>
    let ls := p.premises ++ [p.goal]
    let close := if i == ps.length then ")" else ") ∧"
    ls.zipIdx.map fun (l, j) =>
      (if j == 0 then "(" else "  ") ++ l ++ (if j + 1 == ls.length then close else "")

/-- `x = p`, as an equation even for `Bool`. -/
private def equation (x : String) (p : Pure) : String := s!"{x} = {p.term 51}"

private def freshFact (p : String) : G Known := modifyGet fun (os, n) => (.fact s!"h'{n + 1}" p, os, n + 1)

private def Known.name : Known → String
  | .type x | .fn x .. | .var x _ | .fact x _ => x

/-- What is known, as the premises of a theorem. -/
private def premises (known : List Known) : List String :=
  let rec go (names : List String) : List Known → List String
    | .var x t :: .var y t' :: rest =>
      if t == t' then go (names ++ [x]) (.var y t' :: rest) else binder (names ++ [x]) t :: go [] (.var y t' :: rest)
    | .var x t :: rest => binder (names ++ [x]) t :: go [] rest
    | .type x :: rest => s!"∀ {typeBinder [x]}," :: go [] rest
    | .fn x [] t :: rest => go names (.var x t :: rest)
    | .fn x types t :: rest => s!"∀ {x} : {" → ".intercalate (implicitTypes types ++ [t.lean])}," :: go [] rest
    | .fact _ p :: rest => s!"{p} →" :: go [] rest
    | [] => []
  go [] known
where binder (xs : List String) (t : Ty) : String := s!"∀ {" ".intercalate xs} : {t.lean},"

/-- What the soundness proof calls a theorem, and one path of it. -/
private def Obligation.hyp (o : Obligation) : String :=
  "o'" ++ (o.name.drop (o.routine.length + 1)).toString.replace "." "'"
private def Obligation.pathHyp (o : Obligation) (i : Nat) : String := s!"{o.hyp}'{i}"

private def conj (ps : List String) : String :=
  if ps.isEmpty then "True" else " ∧ ".intercalate ps

/-- A proof of `conj`, or a pattern that takes one apart. -/
private def tuple : List String → String
  | [] => "⟨⟩"
  | [p] => p
  | ps => s!"⟨{", ".intercalate ps}⟩"

/-! ## Routines as functions

Contracts and laws treat routines as functions. The theorems are stated for any functions
that behave like the routines, as far as the theorem is allowed to know: by their contracts
and laws, and by their bodies if a law names them. -/

private def Callee.value : Callee → List Pure → Pure
  | .div, [a, b] => .bin .div a b
  | .mod, [a, b] => .bin .mod a b
  | .routine sig, args => .app (.routine sig.name sig.ty) sig.result args
  | .param f t result, args => .app (.var f t) result args
  | _, _ => .int 0

/-- A routine's result as a function of its parameters. Calls become applications, so
the same call always has the same value. (With a variable for each call, known only by
a contract, this could contradict itself.) `σ` has the values of the local variables. -/
private partial def Core.value (σ : List (String × Pure)) : Core → Pure
  | .ret _ p => p.subst σ
  | .call _ x f args k => k.value ((x, f.value (args.map (·.subst σ))) :: σ)
  | .letIn x p k => k.value ((x, p.subst σ) :: σ)
  | .assert _ k => k.value σ
  | .ite c a b => .ite (c.subst σ) (a.value σ) (b.value σ)
  | .cases xs a h t b => .cases (xs.subst σ) (a.value σ) h t (b.value σ)
  | .omitted _ _ t => .default t
  | .join x _ m k => k.value ((x, m.value σ) :: σ)

private def paramNames (sig : Signature) : List String := sig.params.map (·.1)

/-- The routine, applied to its parameters as a function. -/
private def Signature.app (sig : Signature) : Pure :=
  .app (.routine sig.name sig.ty) sig.result (sig.params.map fun (x, t) => .var x t)

/-- The code of a routine, applied to its parameters. In theorems a function is an ordinary
one, so the code is given a version of it that always returns. -/
private def Signature.run (module : String) (sig : Signature) : String :=
  applied s!"{module}.{sig.name}" <| sig.params.map fun (x, t) =>
    let ys := t.uncurry.1.zipIdx 1 |>.map fun (_, i) => s!"x'{i}"
    if ys.isEmpty then x else s!"(fun {" ".intercalate ys} => pure ({applied x ys}))"

/-- In the theorems, a routine is a variable named after its routine. Here it is the
function that the code computes. -/
private def Pure.real (module : String) (p : Pure) : Pure := p.renameRoutines fun f => s!"{module}.{f}.Value"

/-- `∀ params, requires → p`, on one line. -/
private def Signature.always (sig : Signature) (p : Pure → String) (which : Pure → Pure := id) : String :=
  " ".intercalate (premises (sig.typeNames.map .type ++ sig.params.map (fun (x, t) => .var x t) ++
    sig.requires.map fun q => .fact "" ((which q.prop).prop 26)) ++ [p sig.app])

/-- What a routine ensures, as a function. -/
private def Signature.ensured (sig : Signature) : List Pure :=
  sig.ensures.map (·.prop.subst [("result", sig.app)])

private def CheckedRoutine.equation (r : CheckedRoutine) : String :=
  s!"{r.sig.app.term 51} = {(r.body.value []).term 51}"

private partial def Core.callees : Core → List String
  | .ret .. | .omitted .. => []
  | .call _ _ (.routine sig) args k => sig.name :: args.flatMap (·.routines) ++ k.callees
  | .call _ _ _ _ k | .letIn _ _ k | .assert _ k => k.callees
  | .ite _ a b | .cases _ a _ _ b | .join _ _ a b => a.callees ++ b.callees

/-- The routines that are arguments of others. -/
private partial def Core.passed : Core → List String
  | .ret .. | .omitted .. => []
  | .call _ _ _ args k => args.flatMap (·.routines) ++ k.passed
  | .letIn _ _ k | .assert _ k => k.passed
  | .ite _ a b | .cases _ a _ _ b | .join _ _ a b => a.passed ++ b.passed

/-- The other routines that `r` calls, or passes to a routine that might. -/
def CheckedRoutine.callees (r : CheckedRoutine) : List String :=
  r.body.callees.eraseDups.filter (· != r.sig.name)

/-- A routine that a theorem treats as a function. -/
private structure Subject where
  routine : CheckedRoutine
  /-- Is its body known? -/
  open_ : Bool
  /-- Are its laws known? -/
  lawful : Bool
  /-- Is it ever an argument of another routine? -/
  passed : Bool

private def Spec.functions (s : Spec) : List String := s.prop.routines ++ s.duties.flatMap (·.prop.routines)

private def Signature.functions (sig : Signature) : List String :=
  (sig.requires ++ sig.ensures).flatMap (·.functions)

private partial def Core.asserts : Core → List Spec
  | .ret .. | .omitted .. => []
  | .call _ _ _ _ k | .letIn _ _ k => k.asserts
  | .assert p k => p :: k.asserts
  | .ite _ a b | .cases _ a _ _ b | .join _ _ a b => a.asserts ++ b.asserts

/-- The routines named in `known` and `opened`, and those needed to say what is known about
them, in order. The laws of `self` aren't known yet. -/
private def subjects (rs : List CheckedRoutine) (self : String) (known opened : List String) : List Subject :=
  Prod.snd <| rs.foldr (init := (known ++ opened, [])) fun r (wanted, out) =>
    if !wanted.contains r.sig.name then (wanted, out) else
    let open_ := opened.contains r.sig.name
    let lawful := r.sig.name != self && !r.laws.isEmpty
    (wanted ++ r.sig.functions ++ (if lawful then r.laws.flatMap (·.functions) else []) ++
      (if open_ then r.body.callees else []), 
      { routine := r, open_, lawful, passed := rs.any (·.body.passed.contains r.sig.name) } :: out)

/-- The functions in the theorems for a routine's contract. Other routines that it calls
don't have to be functions: their contracts say all there is to know. -/
private def CheckedRoutine.subjects (rs : List CheckedRoutine) (r : CheckedRoutine) : List Subject :=
  let callees := (rs.filter (r.callees.contains ·.sig.name)).flatMap fun f =>
    f.sig.functions ++ if f.laws.isEmpty then [] else [f.sig.name]
  Leafel.subjects rs r.sig.name (r.sig.functions ++ r.body.asserts.flatMap (·.functions) ++
    r.body.passed ++ callees) []

/-- The functions in the theorems for some of a routine's laws. -/
private def CheckedRoutine.lawSubjects (rs : List CheckedRoutine) (r : CheckedRoutine) (laws : List Spec) : List Subject :=
  Leafel.subjects rs r.sig.name [] (laws.flatMap (·.functions))

/-- What a law comes to: that its calls are allowed, and the law itself. -/
private def Spec.paths (law : Spec) : List (Path × Pure) :=
  let duties := law.duties.foldl (init := []) fun out d =>
    if out.any (·.1.goal == d.prop.prop) then out
    else out ++ [({ pos := d.pos, note := s!"the call to `{d.routine}`", premises := [], goal := d.prop.prop : Path }, d.prop)]
  duties ++ [({ pos := law.pos, note := "the law", premises := [], goal := law.prop.prop }, law.prop)]

/-- A function, and what is known about it, as premises of a theorem. -/
private def Subject.known (s : Subject) : List Known :=
  let sig := s.routine.sig
  let always (p : String) := s!"({sig.always fun _ => p})"
  let facts := (if s.open_ then [always s.routine.equation] else []) ++ sig.ensured.map (always ·.prop) ++
    if s.lawful then s.routine.laws.flatMap fun law => law.paths.map fun (_, p) => p.prop 26 else []
  .fn sig.name sig.typeNames sig.ty :: facts.map (.fact "")

/-- A fact about a call to a routine, where `fact` is about the same call with the real
functions as arguments instead of routines. `p'f` says that those are the same. -/
private def callFact (namespace_ fact : String) (args : List Pure) : String :=
  if !args.any (· matches .routine ..) then fact else
  let same := args.foldl (init := "rfl") fun h a =>
    s!"(congr {h} {if let .routine f _ := a then s!"p'{f}" else "rfl"})"
  s!"(Leafel.{namespace_}.of_eq {same} {fact})"

/-- Steps that prove `Yields c (c.value σ)`, following the shape of the code. -/
private partial def Core.yields (module : String) (σ : List (String × Pure)) : Core → Array String
  | .ret .. => #["exact Leafel.Yields.ret"]
  | .omitted .. => #["exact Leafel.Yields.omitted"]
  | .call _ x f args k =>
    let call := match f with
      | .routine _ => callFact "Yields" "Leafel.Yields.value" args
      | .param .. => "Leafel.Yields.ret"
      | .div => "Leafel.Yields.div"
      | .mod => "Leafel.Yields.mod"
    if k.returns x then #[s!"exact {call}"]
    else #[s!"refine Leafel.Yields.bind {call} ?_"] ++ k.yields module ((x, f.value (args.map (·.subst σ))) :: σ)
  | .letIn x p k => #["yields_let"] ++ k.yields module ((x, p.subst σ) :: σ)
  | .assert _ k => k.yields module σ
  | .ite _ a b => #["refine Leafel.Yields.ite ?_ ?_"] ++ bullet (a.yields module σ) ++ bullet (b.yields module σ)
  | .cases _ a h t b =>
    #["yields_match"] ++ bullet (a.yields module σ) ++ bullet (#[s!"intro {h} {t}"] ++ b.yields module σ)
  | .join x _ m k =>
    if k.returns x then m.yields module σ else
    let v := m.value σ
    #[s!"refine Leafel.Yields.bind (a := {(v.real module).term}) ?_ ?_"] ++ bullet (m.yields module σ) ++ bullet (k.yields module ((x, v) :: σ))

/-- What a fact about all calls to the function is about: its types, its parameters, and its
`requires`. `binders` names them in a `fun`, and `given` applies a fact to them. -/
private def Subject.binders (s : Subject) : List String :=
  s.routine.sig.typeNames.flatMap ([·, "_"]) ++ paramNames s.routine.sig ++
    (s.routine.sig.requires.zipIdx 1).map fun (_, i) => s!"h'{i}"
private def Subject.given (s : Subject) : List String :=
  s.routine.sig.typeNames ++ paramNames s.routine.sig ++ (s.routine.sig.requires.zipIdx 1).map fun (_, i) => s!"h'{i}"

/-- Steps that establish `Subject.known` for the real function: `e'f` says that the code of
`f` computes it and meets its contract, `b'f` that it does what the body says, and `l'f'1'1`
and so on are the laws. This uses `c'f`, which says that `f` is correct, and `l'f`. -/
private def Subject.establish (module : String) (s : Subject) : Array String :=
  let sig := s.routine.sig
  let f := sig.name
  let real := Pure.real module
  let self := sig.run module
  let value := real (s.routine.body.value [])
  let returns := sig.always (which := real) fun app =>
    s!"{self} = pure {(real app).term 1024} ∧ {conj (sig.ensured.map fun q => (real q).prop 36)}"
  let laws := s.routine.laws.zipIdx 1 |>.map fun (law, i) =>
    tuple ((law.paths.zipIdx 1).map fun (_, j) => s!"l'{f}'{i}'{j}")
  let types := sig.typeNames
  -- The routine at the types in scope.
  let at_ (g : String) := applied g (types.map fun x => s!"({x} := {x})")
  #[s!"have e'{f} : {returns} :=",
    -- Without the `have`, Lean might run the code to make the types match.
    s!"  fun {" ".intercalate (s.binders)} => have h' := Leafel.Yields.value.returns ({applied s!"c'{f}" s.given}); h'"] ++
  (if !s.passed then #[] else
    let xs := " ".intercalate (paramNames sig)
    let generic := if types.isEmpty then "" else s!"∀ {" ".intercalate (implicitTypes types)}, "
    #[s!"have p'{f} : {generic}{at_ s!"{module}.{f}"} = fun {xs} => pure ({at_ s!"{module}.{f}.Value"} {xs}) := by",
      s!"  {if types.isEmpty then "" else s!"{applied "intro" (types.flatMap ([·, "_"]))}; "}funext {xs}; exact ({applied s!"e'{f}" (types ++ paramNames sig)}).1"]) ++
  (if !s.open_ then #[] else
    let params := premises (types.map .type ++ sig.params.map fun (x, t) => .var x t)
    #[s!"have y'{f} : {" ".intercalate params} Leafel.Yields ({self}) {value.term 1024} := by",
      s!"  {applied "intro" (types.flatMap ([·, "_"]) ++ paramNames sig)}",
      s!"  unfold {module}.{f}"] ++ indent (s.routine.body.yields module []) ++
    #[s!"have b'{f} : {sig.always (which := real) fun app => s!"{(real app).term 51} = {value.term 51}"} :=",
      s!"  fun {" ".intercalate s.binders} => {applied s!"y'{f}" (types ++ paramNames sig)} _ ({applied s!"e'{f}" s.given}).1"]) ++
  if s.lawful then #[s!"have {tuple laws} := l'{f}"] else #[]

/-- The real function and the proofs of what is known about it, to apply a theorem to. -/
private def Subject.args (module : String) (s : Subject) : List String :=
  let sig := s.routine.sig
  let f := sig.name
  let qs := (sig.ensures.zipIdx 1).map fun (_, i) => s!"q'{i}"
  s!"{module}.{f}.Value" :: (if s.open_ then [s!"b'{f}"] else []) ++
  qs.map (fun q => s!"(fun {" ".intercalate s.binders} => have {tuple qs} := ({applied s!"e'{f}" s.given}).2; {q})") ++
  if s.lawful then (s.routine.laws.zipIdx 1).flatMap fun (law, i) =>
    (law.paths.zipIdx 1).map fun (_, j) => s!"l'{f}'{i}'{j}" else []

/-- What a soundness proof relies on: the name of each hypothesis, and what it says. -/
private def hypotheses (callees : List String) (ss : List Subject) : List (String × String) :=
  ((callees ++ ss.map (·.routine.sig.name)).eraseDups.map fun f => (s!"c'{f}", s!"{f}.Correct")) ++
  (ss.filter (·.lawful)).map fun s => (s!"l'{s.routine.sig.name}", s!"{s.routine.sig.name}.Lawful")

/-- The other routines that must be correct for `r` to be correct and obey its laws. -/
def CheckedRoutine.reliesOn (rs : List CheckedRoutine) (r : CheckedRoutine) : List String :=
  (r.callees ++ (r.subjects rs ++ r.lawSubjects rs r.laws).map (·.routine.sig.name)).eraseDups.filter (· != r.sig.name)

/-- The type of a measure of a routine's arguments. -/
private def measureTy (sig : Signature) : String :=
  " → ".intercalate (sig.params.map (fun (_, t) => paren (t matches .fn ..) t.lean) ++ ["Nat"])

/-- Record that something must hold at this point. Returns the term that proves it here.
With `measured`, the theorem is that some `measure` of the arguments makes it hold. -/
private def oblige (r : CheckedRoutine) (name : String) (kind : Kind) (clausePos : Pos)
    (description : String) (pos : Pos) (note : String) (known : Array Known) (goal : String)
    (measured : Bool := false) : G String := do
  let (os, n) ← get
  let name := s!"{r.sig.name}.{name}"
  let (types, rest) := known.toList.splitAt r.sig.types.length
  let (params, here) := rest.splitAt (r.sig.params.length + r.sig.requires.length)
  let functions ← read
  let common := if measured
    then premises (functions ++ types) ++ [s!"∃ measure : {measureTy r.sig},"] ++ premises params
    else premises (functions ++ types ++ params)
  let i := (os.findIdx? (·.name == name)).getD os.size
  let o := os[i]?.getD { routine := r.sig.name, name, kind, pos := clausePos, description,
                         common, paths := #[] }
  let o := { o with paths := o.paths.push { pos, note, premises := premises here, goal } }
  set (if i < os.size then os.set! i o else os.push o, n)
  return s!"({applied (o.pathHyp o.paths.size) (here.map (·.name))})"

/-- Record that the calls in a contract must be allowed. Nothing else depends on this. -/
private def obligeCalls (r : CheckedRoutine) (known : Array Known) (p : Spec) : G Unit := do
  for d in p.duties do
    discard <| oblige r s!"calls_{d.routine}.{d.clause}" .requires d.pos
      s!"`{r.sig.name}` calls `{d.routine}`, which requires `{d.text}`" d.pos s!"the call to `{d.routine}`" known d.prop.prop

/-- Walk every path through a routine's body, collecting obligations and writing
the matching steps of the soundness proof. `done` proves that the value at the
end of a path is acceptable. -/
private partial def walk (module : String) (r : CheckedRoutine) (known : Array Known) (c : Core)
    (done : Array Known → Pos → Pure → G (Array String)) : G (Array String) := do
  match c with
  | .ret pos p => return #["refine Leafel.Returns.ret ?_"] ++ (← done known pos p)
  | .letIn x p k =>
    let h ← freshFact (equation x p)
    return #["returns_let", s!"intro {x} {h.name}"] ++
      (← walk module r (known ++ #[.var x p.ty, h]) k done)
  | .assert p k =>
    obligeCalls r known p
    let proof ← oblige r p.name .assert p.pos s!"`{r.sig.name}` asserts `{p.text}`" p.pos
      "the assertion" known p.prop.prop
    let h ← freshFact (p.prop.prop 26)
    return #[s!"have {h.name} := {proof}"] ++ (← walk module r (known.push h) k done)
  | .ite c a b =>
    let h ← freshFact (c.prop 26)
    let h' ← freshFact ((Pure.not c).prop 26)
    return #["refine Leafel.Returns.ite ?_ ?_"] ++
      bullet (#[s!"intro {h.name}"] ++ (← walk module r (known.push h) a done)) ++
      bullet (#[s!"intro {h'.name}"] ++ (← walk module r (known.push h') b done))
  | .cases xs a x rest b =>
    let elem := match xs.ty with | .list t => t | t => t
    let h ← freshFact (Pure.bin .eq xs (.list elem [])).prop
    let h' ← freshFact (Pure.bin .eq xs (.bin .cons (.var x elem) (.var rest xs.ty))).prop
    return #["returns_match"] ++
      bullet (#[s!"intro {h.name}"] ++ (← walk module r (known.push h) a done)) ++
      bullet (#[s!"intro {x} {rest} {h'.name}"] ++
        (← walk module r (known ++ #[.var x elem, .var rest xs.ty, h']) b done))
  | .omitted pos isNil _ =>
    let proof ← oblige r s!"omits.{if isNil then "nil" else "cons"}" .requires pos
      s!"`{r.sig.name}` omits the case `{omittedCase isNil}`, so it must be impossible" pos "the `match`" known "False"
    return #[s!"exact {proof}.elim"]
  | .join x t m k =>
    return #[s!"refine Leafel.Returns.{if k.returns x then "last" else "bind"}Join ?_"] ++ (← walk module r known m fun known _ p => do
      let h ← freshFact (equation x p)
      return #[s!"intro {x} {h.name}"] ++
        (← walk module r (known ++ #[.var x t, h]) k done))
  | .call pos x (.routine sig) args k =>
    let σ := (sig.params.map (·.1)).zip args
    let note := s!"the call to `{sig.name}`"
    let mut proofs := []
    for p in sig.requires do
      proofs := proofs ++ [← oblige r s!"calls_{sig.name}.{p.name}" .requires pos
        s!"`{r.sig.name}` calls `{sig.name}`, which requires `{p.text}`" pos note known (p.prop.subst σ).prop]
    let value := (Callee.routine sig).value args
    let passed := args
    let args := args.map fun a => (a.real module).term 1024
    let mut callee := applied s!"c'{sig.name}" (sig.types.map fun t => paren (t matches .list _) t.lean)
    if sig.name == r.sig.name then
      let smaller ← oblige r "terminates" .terminates r.pos
        s!"`{sig.name}` terminates: some measure of its arguments gets smaller whenever it calls itself"
        pos note known (measured := true)
        s!"{applied "measure" (passed.map (·.term 1024))} < {applied "measure" (paramNames r.sig)}"
      callee := "ih'"
      proofs := s!"(Leafel.measure_step {smaller} k'lt)" :: proofs
    let mut call := s!"({applied callee (args ++ proofs)})"
    let σ := ("result", Pure.var x sig.result) :: σ
    let mut facts ← sig.ensures.mapM fun p => freshFact ((p.prop.subst σ).prop 26)
    let mut pattern := if facts.isEmpty then "_" else tuple (facts.map (·.name))
    if (← read).any (·.name == sig.name) then
      let h ← freshFact (equation x value)
      call := s!"(Leafel.Returns.value {call})"
      pattern := tuple (h.name :: if facts.isEmpty then ["_"] else facts.map (·.name))
      facts := h :: facts
    after x (callFact "Returns" call passed) pattern (known ++ #[.var x sig.result] ++ facts) k
  | .call _ x (.param f t result) args k =>
    let h ← freshFact (equation x (.app (.var f t) result args))
    after x "Leafel.Returns.apply" h.name (known ++ #[.var x result, h]) k
  | .call pos x f args k =>
    let (name, op) := if f matches .div then ("div", Op.div) else ("mod", Op.mod)
    let [a, b] := args | return #[]
    let proof ← oblige r s!"calls_{name}.nonzero" .requires pos
      s!"`{r.sig.name}` uses `{op.lean}`, which requires a nonzero divisor" pos
      s!"the division by `{b.term}`" known (Pure.bin .ne b (.int 0)).prop
    let h ← freshFact (equation x (.bin op a b))
    after x s!"(Leafel.{name}_returns {proof})" h.name (known ++ #[.var x .int, h]) k
where
  /-- Carry on after a call that binds `x`. -/
  after (x callee pattern : String) (known : Array Known) (k : Core) : G (Array String) := do
    return #[s!"refine Leafel.Returns.{if k.returns x then "last" else "bind"} {callee} ?_", s!"intro {x} {pattern}"] ++ (← walk module r known k done)

private def postcondition (module : String) (sig : Signature) : String :=
  conj (sig.ensures.map fun p => (p.prop.real module).prop 36)

/-- `∀ params, requires → ... →` the routine returns a result satisfying `ensures`. -/
private def CheckedRoutine.correct (module : String) (r : CheckedRoutine) : Array String :=
  let sig := r.sig
  (premises (sig.typeNames.map .type ++ sig.params.map (fun (x, t) => .var x t) ++
    sig.requires.map fun p => .fact "" ((p.prop.real module).prop 26))).toArray ++
  #[s!"∃ result, {sig.run module} = pure result ∧ {postcondition module sig}"]

/-- The theorems about a routine, and the proof that they make it correct. Routines
get their full names here, since a clause may be named after one. -/
private def CheckedRoutine.prove (module : String) (rs : List CheckedRoutine) (r : CheckedRoutine) :
    Array Obligation × Array String :=
  let sig := r.sig
  let ss := r.subjects rs
  let setup := ss.toArray.flatMap (·.establish module) ++
    if sig.types.isEmpty then #[] else #[applied "intro" (sig.typeNames.flatMap ([·, "_"]))]
  let self := s!"{module}.{sig.name}"
  let go : G (Array String) := do
    let pres ← sig.requires.mapM fun p => freshFact (p.prop.prop 26)
    let known := sig.typeNames.map .type ++ (sig.params.map fun (x, t) => Known.var x t) ++ pres
    let body ← walk module r known.toArray r.body fun known pos p => do
      let proofs ← sig.ensures.mapM fun q =>
        oblige r q.name .ensures q.pos s!"`{sig.name}` ensures `{q.text}`" pos "this result" known
          (q.prop.subst [("result", p)]).prop
      return #[s!"exact {tuple proofs}"]
    sig.requires.forM (obligeCalls r known.toArray)
    let after := known ++ [.var "result" sig.result] ++ sig.ensures.map fun q => .fact "" (q.prop.prop 26)
    sig.ensures.forM (obligeCalls r after.toArray)
    let xs := sig.params.map (·.1)
    let hs := pres.map (·.name)
    let functions := ss.flatMap (·.args module) ++ sig.typeNames
    -- Split each theorem into its paths. The measure has been chosen already.
    let split := (← get).1.map fun o =>
      let parts := (List.range o.paths.size).map fun i => o.pathHyp (i + 1)
      s!"have {tuple parts} := {applied o.hyp ((if o.kind == .terminates then [] else functions) ++ xs ++ hs)}"
    let steps := split ++ #[s!"unfold {self}"] ++ body
    if !r.recursive then
      return setup ++ (if (xs ++ hs).isEmpty then #[] else #[applied "intro" (xs ++ hs)]) ++
          #[s!"show Leafel.Returns ({sig.run module}) fun result => {postcondition module sig}"] ++ steps
    -- Induction on the measure.
    let size := applied "measure'" xs
    return setup ++ #[s!"obtain ⟨measure', o'terminates⟩ := {applied "o'terminates" functions}",
        s!"suffices main' : ∀ k' : Nat, {" ".intercalate (sig.params.map fun (x, t) => s!"∀ {x} : {t.lean},")} {size} < k' →",
        s!"    {" ".intercalate (sig.requires.map fun p => s!"{(p.prop.real module).prop 26} →")} Leafel.Returns ({sig.run module}) fun result => {postcondition module sig} from",
        s!"  {if xs.isEmpty then "" else s!"fun {" ".intercalate xs} => "}{applied "main' _" xs} (Nat.lt_succ_self _)",
        "intro k'",
        "induction k' with",
        s!"| zero => {applied "intro" (xs ++ ["k'lt"])}; exact (Nat.not_lt_zero _ k'lt).elim",
        "| succ k' ih' =>",
        s!"  {applied "intro" (xs ++ ["k'lt"] ++ hs)}"] ++ indent steps
  let (proof, os, _) := (go.run (ss.flatMap (·.known))).run (#[], 0)
  let hyps := os.map (fun o => s!"({o.hyp} : {module}.{o.name})") ++
    ((hypotheses r.callees ss).map fun (h, p) => s!"({h} : {module}.{p})").toArray
  (os, #[s!"theorem {sig.name}.sound"] ++ indent (indent hyps) ++ #[s!"    : {self}.Correct := by"] ++
    indent proof)

/-! ## Laws -/

/-- The theorem for a law. -/
private def CheckedRoutine.lawObligation (rs : List CheckedRoutine) (r : CheckedRoutine) (law : Spec) : Obligation :=
  { routine := r.sig.name, name := s!"{r.sig.name}.{law.name}", kind := .satisfies, pos := law.pos,
    description := s!"`{r.sig.name}` satisfies `{law.text}`"
    common := premises ((r.lawSubjects rs [law]).flatMap (·.known)), paths := (law.paths.map (·.1)).toArray }

/-- The laws, about what the code computes. -/
private def CheckedRoutine.lawful (module : String) (r : CheckedRoutine) : Array String :=
  #[conj <| r.laws.map fun law => match law.paths with
    | [(_, p)] => (p.real module).prop 36
    | ps => s!"({conj (ps.map fun (_, p) => s!"({(p.real module).prop})")})"]

/-- The proof that the theorems for a routine's laws make them true of the code. -/
private def CheckedRoutine.proveLawful (module : String) (rs : List CheckedRoutine) (r : CheckedRoutine) : Array String :=
  let ss := r.lawSubjects rs r.laws
  let laws := r.laws.map fun law =>
    applied (r.lawObligation rs law).hyp <| (r.lawSubjects rs [law]).flatMap fun s =>
      s.args module
  let hyps := r.laws.map (fun law => s!"({(r.lawObligation rs law).hyp} : {module}.{r.sig.name}.{law.name})") ++
    (hypotheses [] ss).map fun (h, p) => s!"({h} : {module}.{p})"
  #[s!"theorem {r.sig.name}.lawful"] ++ indent (indent hyps.toArray) ++
    #[s!"    : {module}.{r.sig.name}.Lawful := by"] ++
    indent ((ss.toArray.flatMap (·.establish module)).push s!"exact {tuple laws}")

structure Output where
  code : String
  theorems : String
  soundness : String
  obligations : Array Obligation
  /-- Combines all the proofs into proofs of `goals`. -/
  combined : String
  /-- What has to be proved in the end, without the module. -/
  goals : List String

private def lines (ls : Array String) : String := "\n".intercalate ls.toList

private def statement (doc name : String) (body : Array String) : String :=
  -- Source text quoted in the comment must not be able to end it.
  lines <| #[s!"/-- {doc.replace "-/" "- /"} -/", s!"def {name} : Prop :="] ++ indent body

private def CheckedPredicate.lean (p : CheckedPredicate) : String :=
  lines #[s!"abbrev {applied s!"Predicate.{p.name}" (typeBinders p.types)} {binders p.params} : Prop :=", s!"  {p.body.prop}"]

def generate (module : String) (source : CheckedFile) : Output := Id.run do
  let rs := source.routines
  let file (what : String) (imports : List String) (body : List String) : String :=
    "\n\n".intercalate <|
      [s!"-- {what}\n-- Generated by `leafel gen` from src/{module}.leafel. Do not edit.",
       "\n".intercalate (imports.map ("import " ++ ·)), s!"namespace {module}",
       "set_option linter.unusedVariables false"] ++ body ++ [s!"end {module}\n"]
  let proved := rs.map fun r => (r, r.prove module rs)
  let functions := rs.flatMap fun r => (r.subjects rs ++ r.lawSubjects rs r.laws).map (·.routine.sig.name)
  let laws (r : CheckedRoutine) : List Obligation := r.laws.map (r.lawObligation rs)
  let combine (r : CheckedRoutine) (goal how : String) (os : List Obligation) (hs : List (String × String)) : String :=
    let self := s!"{module}.{r.sig.name}"
    s!"theorem {self}.{goal}.proof : {self}.{goal} :=\n  " ++ applied s!"{self}.{how}"
      (os.map (s!"{module}.{·.name}.proof") ++ hs.map fun (_, p) => s!"{module}.{p}.proof") ++ "\n"
  return {
    code := file "The program." ["Leafel.Runtime"] (rs.map fun r => lines r.code)
    theorems := file "What has to be proved. `Correct` is the goal for each routine, and `Lawful` if it has laws; the rest are steps toward them."
      [s!"Generated.{module}.Code"] <| source.predicates.map (·.lean) ++ proved.flatMap fun (r, os, _) =>
        (if functions.contains r.sig.name then
          [lines #[s!"/-- What `{r.sig.name}` returns, as a function. -/",
            s!"noncomputable abbrev {applied s!"{r.sig.name}.Value" (implicitTypes r.sig.typeNames)} {binders r.sig.params} : {r.sig.result.lean} :=",
            s!"  Leafel.value ({r.sig.run module})"]] else []) ++
        statement s!"`{r.sig.name}` returns a result, and the result satisfies its contract."
          s!"{r.sig.name}.Correct" (r.correct module) ::
        (os.map fun o => statement o.description o.name o.statement).toList ++
        (if r.laws.isEmpty then [] else
          [statement s!"The code of `{r.sig.name}` satisfies its laws." s!"{r.sig.name}.Lawful" (r.lawful module)]) ++
        (laws r).map fun o => statement o.description o.name o.statement
    soundness := file "Proofs that the theorems about each routine make its code correct."
      [s!"Generated.{module}.Theorems", "Leafel.Soundness"] <| proved.flatMap fun (r, _, p) =>
        lines p :: if r.laws.isEmpty then [] else [lines (r.proveLawful module rs)]
    obligations := (proved.map fun (r, os, _) => os ++ (laws r).toArray).toArray.flatten
    combined := String.join <| proved.flatMap fun (r, os, _) =>
      combine r "Correct" "sound" os.toList (hypotheses r.callees (r.subjects rs)) ::
      if r.laws.isEmpty then [] else
        [combine r "Lawful" "lawful" (laws r) (hypotheses [] (r.lawSubjects rs r.laws))]
    goals := rs.flatMap fun r =>
      s!"{r.sig.name}.Correct" :: if r.laws.isEmpty then [] else [s!"{r.sig.name}.Lawful"] }

/-- A program that evaluates one expression, and tests the contracts of the calls in it. -/
def generateEval (module : String) (e : Core) (t : Ty) : String :=
  lines <| #[s!"import Generated.{module}.Code", s!"open {module} in",
    "def main : IO UInt32 := Leafel.report (do"] ++ indent (indent (e.code "the expression" (test := true))) ++
    #[s!"  : {runTy t})", ""]

end Leafel
