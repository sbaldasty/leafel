import Translator.Validity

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

/-- Bind types in a theorem. They have values, as every Leafel type does, and some meaning
of which values are valid. -/
def typeBinder (xs : List String) : String :=
  " ".intercalate (xs.map fun x => s!"({x} : Type) [Nonempty {x}] [Leafel.Valid {x}]")

mutual

/-- Print as a Lean value. A `Bool` comes out as a `Bool`. -/
partial def Pure.term (prec : Nat := 0) (e : Pure) : String :=
  match e with
  | .var x _ | .routine x _ => x
  | .int n => toString n
  | .bool b => toString b
  | .string s => s.quote
  | .list t es => s!"([{", ".intercalate (es.map fun e => e.term)}] : {(Ty.list t).lean})"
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
  | .not _ | .quant .. | .holds .. | .forallTypes .. | .valid _ => paren (prec > 1023) s!"decide ({e.prop})"
  | .make r ts es =>
    let made := " ".intercalate (s!"{r}.mk" :: es.map (·.term 1024))
    -- Lean can't always tell the type parameters from the fields, as with `1` or `[]`.
    if ts.isEmpty then paren (prec > 1023) made else s!"({made} : {(Ty.record r ts).lean})"
  | .field a _ f _ => s!"{a.term 1024}.{f}"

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
  | .valid a => paren (prec > 1023) s!"Leafel.valid {a.term 1024}"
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

private def runTy (t : Ty) : String := s!"Leafel.Run {Ty.showArg t}"

/-- A step that tests a contract, if that is possible. -/
private def testLines (who kind : String) (s : Spec) (σ : List (String × Pure) := []) : Array String :=
  let p := s.prop.subst σ
  if p.testable then #[s!"Leafel.check ({p.prop}) {(s!"{who} {kind} {s.text}").quote}"] else #[]

private def omittedCase (isNil : Bool) : String := if isNil then "[]" else "x :: rest"

/-- The code of `who`. With `test`, it tests its assertions, the contracts of what it
calls, and the invariants of the records it makes. Only `leafel eval` does that, and only
for the expression itself. -/
private partial def Core.code (recs : List CheckedRecord) (who : String) (test : Bool := false) : Core → Array String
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
    before ++ if !test && k.returns x then #[call] else #[s!"let {x} ← {call}"] ++ after ++ k.code recs who test
  | .letIn x p k => #[s!"let {x} : {p.ty.lean} := {p.term}"] ++ k.code recs who test
  | .assert p k => (if test then testLines who "asserts" p else #[]) ++ k.code recs who test
  | .ite c a b =>
    #[s!"if {c.prop} then do"] ++ indent (a.code recs who test) ++ #["else do"] ++ indent (b.code recs who test)
  | .cases xs a h t b =>
    #[s!"match {xs.term} with", "| [] => do"] ++ indent (a.code recs who test) ++
    #[s!"| {h} :: {t} => do"] ++ indent (b.code recs who test)
  | .omitted _ isNil _ => #[s!"Leafel.omitted {s!"{who} has no case for {omittedCase isNil}".quote}"]
  | .make _ x r ts args k =>
    let value := Pure.make r ts args
    let tests := if !test then #[] else
      let rd := (recs.find? (·.name == r)).getD default
      rd.invariant.toArray.flatMap fun c =>
        testLines s!"{who} makes a {r}, which" "requires" (c.instTypes (rd.types.zip ts)) (rd.fields.map (·.1) |>.zip args)
    tests ++ #[s!"let {x} : {(Ty.record r ts).lean} := {value.term}"] ++ k.code recs who test
  | .join x t m k =>
    if !test && k.returns x then m.code recs who else
    #[s!"let {x} ← (do"] ++ indent (indent (m.code recs who test)) ++ #[s!"  : {runTy t})"] ++ k.code recs who test

/-- The type of a parameter in the code, where calling a function may fail. -/
private def codeTy (t : Ty) : String :=
  let (params, result) := t.uncurry
  if params.isEmpty then t.lean else " → ".intercalate (params.map (·.lean) ++ [runTy result])

private def CheckedRoutine.code (recs : List CheckedRecord) (r : CheckedRoutine) : Array String :=
  let sig := r.sig
  #[s!"def {applied sig.name (typeBinders sig.typeNames ++ sig.params.map fun (x, t) => s!"({x} : {codeTy t})")} : {runTy sig.result} := do"] ++
  indent (r.body.code recs sig.name) ++ (if r.recursive then #["partial_fixpoint"] else #[])

private def CheckedRecord.code (rd : CheckedRecord) : Array String :=
  #[s!"structure {applied rd.name (rd.types.map fun x => s!"({x} : Type)")} where"] ++ rd.fields.toArray.map (fun (f, t) => s!"  {f} : {t.lean}") ++
    #["  deriving Nonempty, DecidableEq, Repr"]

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
  /-- The routine it is about, or the record. -/
  owner : String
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
  /-- A type parameter, with a meaning for valid values. -/
  | type (x : String)
  /-- A routine as a function, which may be generic. -/
  | fn (x : String) (types : List String) (t : Ty)
  | var (x : String) (t : Ty)
  | fact (name : String) (prop : String)
  /-- That `x` is valid. Theorems that people prove leave this out unless `shown`: they
  don't need it where they know what `x` is. -/
  | validity (x name : String) (prop : Pure) (shown : Bool := true)
  /-- `h` defines a variable, as in `x = e`. Only a proof of what a routine computes needs to
  know: it replaces the variable with its definition. -/
  | defines (h : String)
  /-- A rule that tells which way the code went, for `simp` in a proof of what a routine
  computes, such as `ite_eq_left h`. -/
  | rule (r : String)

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

private def freshValidity (x : String) (p : Pure) (shown : Bool := true) : G Known :=
  modifyGet fun (os, n) => (.validity x s!"h'{n + 1}" p shown, os, n + 1)

private def Known.name : Known → String
  | .type x | .fn x .. | .var x _ | .fact x _ | .validity _ x .. | .defines x | .rule x => x

/-- Is this in the theorems that people prove? -/
private def Known.shown : Known → Bool
  | .validity _ _ _ shown => shown
  | .defines _ | .rule _ => false
  | _ => true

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
    | .validity _ _ p _ :: rest => s!"{p.prop 26} →" :: go [] rest
    | _ :: rest => go [] rest
    | [] => []
  go [] (known.filter (·.shown))
where binder (xs : List String) (t : Ty) : String := s!"∀ {" ".intercalate xs} : {t.lean},"

/-- What the soundness proof calls a theorem, and one path of it. -/
private def Obligation.hyp (o : Obligation) : String :=
  "o'" ++ (o.name.drop (o.owner.length + 1)).toString.replace "." "'"
private def Obligation.pathHyp (o : Obligation) (i : Nat) : String := s!"{o.hyp}'{i}"

private def conj (ps : List String) : String :=
  if ps.isEmpty then "True" else " ∧ ".intercalate ps

/-- A proof of `conj`, or a pattern that takes one apart. -/
private def tuple : List String → String
  | [] => "⟨⟩"
  | [p] => p
  | ps => s!"⟨{", ".intercalate ps}⟩"

/-! ## Validity

Every value of a record type satisfies the record's invariant, and so does every record
inside a value. Theorems assume this of what a routine is given and what its calls return,
and making a record has to show it. A type parameter could stand for a record, so theorems
take some meaning of validity for each, `Leafel.Valid`, assume it of the values they are
given, and promise it of the results. The soundness proofs show validity, following the
shape of the values. -/

/-- The parameters that have to be valid, and what that means. -/
def Signature.validity (recs : List CheckedRecord) (sig : Signature) : List (String × Pure) :=
  sig.params.filterMap fun (x, t) => (t.validity recs (.var x t)).map fun p => (x, p)

/-- What it means for the result of `sig` to be valid, if anything. -/
def Signature.resultValidity (recs : List CheckedRecord) (sig : Signature) (result : Pure) : Option Pure :=
  sig.result.validity recs result

/-- The routines that the invariants of a type call. -/
def Ty.invariantRoutines (recs : List CheckedRecord) (t : Ty) : List String :=
  ((t.validity recs (.var "x" t)).map (·.routines)).getD []

/-- The types of the values that the code of a routine works with. -/
private partial def Core.tys : Core → List Ty
  | .ret _ p => [p.ty]
  | .omitted .. => []
  | .call _ _ f _ k => (match f with | .routine sig => [sig.result] | .param _ _ t => [t] | _ => []) ++ k.tys
  | .letIn _ p k => p.ty :: k.tys
  | .assert _ k => k.tys
  | .make _ _ r ts _ k => .record r ts :: k.tys
  | .ite _ a b => a.tys ++ b.tys
  | .cases xs a _ _ b => xs.ty :: a.tys ++ b.tys
  | .join _ t a b => t :: a.tys ++ b.tys

/-- The routines that the invariants of the values in a routine call. -/
def CheckedRoutine.invariantRoutines (recs : List CheckedRecord) (r : CheckedRoutine) : List String :=
  ((r.sig.result :: r.sig.params.map (·.2)) ++ r.body.tys).flatMap (·.invariantRoutines recs) |>.eraseDups

/-- `P` in the lemmas about validity: what validity means for values of type `t`. -/
private def validLambda (module : String) (recs : List CheckedRecord) (t : Ty) : String :=
  match t.validity recs (.var "v'" t) with
  | some p => s!"(fun (v' : {t.lean}) => {(p.renameRoutines fun f => s!"{module}.{f}.Value").prop})"
  | none => s!"(fun (v' : {t.lean}) => True)"

/-- Which arguments a valid function of type `t` must be given valid, for it to return a
valid result: all of them, as `Leafel.Valid` has it, unless the type has records in it and
validity is written out. Then only those that can be invalid. -/
private def premised (recs : List CheckedRecord) (t : Ty) : List Bool :=
  t.uncurry.1.map fun p => !t.hasRecord || (p.validity recs (.var "x" p)).isSome

/-- A proof that a value of type `t` is valid where there is nothing to it, or where every
type parameter means `Leafel.Valid.trivial`. -/
private partial def trivialProof (recs : List CheckedRecord) : Ty → String
  | .list u => s!"(fun _ _ => {trivialProof recs u})"
  | t@(.fn ..) =>
    let (params, result) := t.uncurry
    let n := params.length + ((premised recs t).filter id).length
    s!"(fun {" ".intercalate (List.replicate n "_")} => {trivialProof recs result})"
  -- A record with type parameters, at types that are always valid: the parts are those of
  -- its fields.
  | .record r args =>
    let rd := (recs.find? (·.name == r)).getD default
    let parts := rd.fields.filterMap fun (_, t) =>
      if (t.validity recs (.var "x" t)).isNone then none else some (trivialProof recs (t.inst (rd.types.zip args)))
    match parts with
    | [] => "trivial"
    | [p] => p
    | ps => s!"⟨{", ".intercalate ps}⟩"
  | _ => "trivial"

/-- Part `i` of a proof `p` of `n` things joined by `∧`. -/
private def part (p : String) (i n : Nat) : String :=
  if n ≤ 1 then p else
  s!"({p}){String.join (List.replicate i ".2")}{if i + 1 == n then "" else ".1"}"

/-- A proof that `e` is valid, from what is known about the variables in it. -/
private partial def validProof (module : String) (recs : List CheckedRecord) (known : Array Known) (e : Pure) : String :=
  let lam := validLambda module recs
  let vp := validProof module recs known
  let elem := match e.ty with | .list t => t | t => t
  if (e.ty.validity recs e).isNone then trivialProof recs e.ty else
  match e with
  | .var x _ => (known.findSome? fun | .validity y n .. => if x == y then some n else none | _ => none).getD "(by assumption)"
  | .field a r f _ =>
    let rd := (recs.find? (·.name == r)).getD default
    let fields := rd.fields.filter fun (_, t) => (t.validity recs (.var "x" t)).isSome
    part (vp a) (fields.findIdx (·.1 == f)) (fields.length + rd.invariant.length)
  | .list _ es =>
    es.foldr (init := s!"(Leafel.valid_nil (P := {lam elem}))") fun e rest =>
      s!"(Leafel.valid_cons (P := {lam elem}) {vp e} {rest})"
  | .bin .cons a b => s!"(Leafel.valid_cons (P := {lam elem}) {vp a} {vp b})"
  | .bin .append a b => s!"(Leafel.valid_append (P := {lam elem}) {vp a} {vp b})"
  | .ite _ a b => s!"(Leafel.valid_ite (P := {lam e.ty}) {vp a} {vp b})"
  | _ => "(by assumption)"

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
  | .make _ x r ts args k => k.value ((x, .make r ts (args.map (·.subst σ))) :: σ)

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

/-- `∀ params, valid → requires → p`, on one line. -/
private def Signature.always (recs : List CheckedRecord) (sig : Signature) (p : Pure → String) (which : Pure → Pure := id) : String :=
  " ".intercalate (premises (sig.typeNames.map .type ++ sig.params.map (fun (x, t) => .var x t) ++
    (sig.validity recs).map (fun (_, v) => .fact "" ((which v).prop 26)) ++
    sig.requires.map fun q => .fact "" ((which q.prop).prop 26)) ++ [p sig.app])

/-- What a routine ensures, as a function: that its result is valid, and its `ensures`. -/
private def Signature.ensured (recs : List CheckedRecord) (sig : Signature) : List Pure :=
  (sig.resultValidity recs sig.app).toList ++
  sig.ensures.map (·.prop.subst [("result", sig.app)])

/-- The names of the facts that the parameters are valid. -/
private def Signature.validNames (recs : List CheckedRecord) (sig : Signature) : List String :=
  (sig.validity recs).zipIdx.map fun (_, i) => s!"v'{i + 1}"

private def CheckedRoutine.equation (r : CheckedRoutine) : String :=
  s!"{r.sig.app.term 51} = {(r.body.value []).term 51}"

private partial def Core.callees : Core → List String
  | .ret .. | .omitted .. => []
  | .call _ _ (.routine sig) args k => sig.name :: args.flatMap (·.routines) ++ k.callees
  | .call _ _ _ _ k | .letIn _ _ k | .assert _ k | .make _ _ _ _ _ k => k.callees
  | .ite _ a b | .cases _ a _ _ b | .join _ _ a b => a.callees ++ b.callees

/-- The other routines that `r` calls, or passes to a routine that might. -/
def CheckedRoutine.callees (r : CheckedRoutine) : List String :=
  r.body.callees.eraseDups.filter (· != r.sig.name)

/-- Does the body pass a routine that isn't the same as a pure function? -/
def CheckedRoutine.passesImpure (recs : List CheckedRecord) (rs : List CheckedRoutine) (r : CheckedRoutine) : Bool :=
  r.body.passed.any fun g => (rs.find? (·.sig.name == g)).any (!·.sig.passedPure recs)

/-- A routine that a theorem treats as a function. -/
private structure Subject where
  routine : CheckedRoutine
  /-- Is its body known? -/
  open_ : Bool
  /-- Are its laws known? -/
  lawful : Bool
  /-- Is it an argument of another routine, in a body that is known? -/
  passed : Bool
  /-- Is its body known, and does that follow only from a proof of what it computes? -/
  computes : Bool := false

private def Spec.functions (s : Spec) : List String := s.prop.routines ++ s.duties.flatMap (·.prop.routines)

private def Signature.functions (recs : List CheckedRecord) (sig : Signature) : List String :=
  (sig.requires ++ sig.ensures).flatMap (·.functions) ++
    (sig.result :: sig.params.map (·.2)).flatMap (·.invariantRoutines recs)

private partial def Core.asserts : Core → List Spec
  | .ret .. | .omitted .. => []
  | .call _ _ _ _ k | .letIn _ _ k | .make _ _ _ _ _ k => k.asserts
  | .assert p k => p :: k.asserts
  | .ite _ a b | .cases _ a _ _ b | .join _ _ a b => a.asserts ++ b.asserts

/-- The routines named in `known` and `opened`, and those needed to say what is known about
them, in order. The laws of `self` aren't known yet. -/
private def subjects (recs : List CheckedRecord) (rs : List CheckedRoutine) (self : String) (known opened : List String) : List Subject :=
  let ss := Prod.snd <| rs.foldr (init := (known ++ opened, ([] : List Subject))) fun r (wanted, out) =>
    if !wanted.contains r.sig.name then (wanted, out) else
    let open_ := opened.contains r.sig.name
    let lawful := r.sig.name != self && !r.laws.isEmpty
    (wanted ++ r.sig.functions recs ++ (if lawful then r.laws.flatMap (·.functions) else []) ++
      (if open_ then r.body.callees else []), 
      { routine := r, open_, lawful, passed := false, computes := open_ && r.passesImpure recs rs } :: out)
  ss.map fun s => { s with passed := ss.any fun o => o.open_ && o.routine.body.passed.contains s.routine.sig.name }

/-- The functions in the theorems for a routine's contract. Other routines that it calls
don't have to be functions: their contracts say all there is to know. -/
private def CheckedRoutine.subjects (recs : List CheckedRecord) (rs : List CheckedRoutine) (r : CheckedRoutine) : List Subject :=
  let callees := (rs.filter (r.callees.contains ·.sig.name)).flatMap fun f =>
    f.sig.functions recs ++ if f.laws.isEmpty then [] else [f.sig.name]
  Leafel.subjects recs rs r.sig.name (r.sig.functions recs ++ r.body.asserts.flatMap (·.functions) ++
    r.body.passed ++ callees ++ r.invariantRoutines recs) []

/-- The functions in the theorems for some of a routine's laws. -/
private def CheckedRoutine.lawSubjects (recs : List CheckedRecord) (rs : List CheckedRoutine) (r : CheckedRoutine) (laws : List Spec) : List Subject :=
  Leafel.subjects recs rs r.sig.name [] (laws.flatMap (·.functions))

/-- What a law comes to: that its calls are allowed, and the law itself. -/
private def Spec.paths (law : Spec) : List (Path × Pure) :=
  let duties := law.duties.foldl (init := []) fun out d =>
    if out.any (·.1.goal == d.prop.prop) then out
    else out ++ [({ pos := d.pos, note := s!"the call to `{d.routine}`", premises := [], goal := d.prop.prop : Path }, d.prop)]
  duties ++ [({ pos := law.pos, note := "the law", premises := [], goal := law.prop.prop }, law.prop)]

/-- A function, and what is known about it, as premises of a theorem. -/
private def Subject.known (recs : List CheckedRecord) (s : Subject) : List Known :=
  let sig := s.routine.sig
  let always (p : String) := s!"({sig.always recs fun _ => p})"
  let facts := (if s.open_ then [always s.routine.equation] else []) ++ (sig.ensured recs).map (always ·.prop) ++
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
  | .make _ x r ts args k => #["yields_let"] ++ k.yields module ((x, .make r ts (args.map (·.subst σ))) :: σ)
  | .assert _ k => k.yields module σ
  | .ite _ a b => #["refine Leafel.Yields.ite ?_ ?_"] ++ bullet (a.yields module σ) ++ bullet (b.yields module σ)
  | .cases _ a h t b =>
    #["yields_match"] ++ bullet (a.yields module σ) ++ bullet (#[s!"intro {h} {t}"] ++ b.yields module σ)
  | .join x _ m k =>
    if k.returns x then m.yields module σ else
    let v := m.value σ
    #[s!"refine Leafel.Yields.bind (a := {(v.real module).term}) ?_ ?_"] ++ bullet (m.yields module σ) ++ bullet (k.yields module ((x, v) :: σ))

/-! ## Functions as arguments

The code of a routine that takes functions is given functions that may fail, while its
theorems are about pure ones. Its statement of correctness is about any functions that agree
with the pure ones on valid arguments: whichever it is given, it computes what its pure
version computes. So a routine that is only correct for valid arguments, such as one that
takes a record, can be an argument too. -/

/-- Does the routine take functions? -/
def Signature.higherOrder (sig : Signature) : Bool := sig.params.any (·.2 matches .fn ..)

/-- The parameters that are functions. -/
private def Signature.functionParams (sig : Signature) : List (String × Ty) :=
  sig.params.filter (·.2 matches .fn ..)

/-- The parameters of a function of type `t`, named, and whether the function that is given
for it has to agree with the pure one there: where the argument is valid, if it can be invalid. -/
private def agreeOn (recs : List CheckedRecord) (t : Ty) : List (String × Ty × Option Pure) :=
  t.uncurry.1.zipIdx.map fun (p, i) => (s!"x'{i + 1}", p, p.validity recs (.var s!"x'{i + 1}" p))

/-- `f'`, which the code of a routine is given for its parameter `f` of type `t`, agrees
with `f` on valid arguments. -/
private def agreement (module : String) (recs : List CheckedRecord) (f : String) (t : Ty) : String :=
  let xs := agreeOn recs t
  let pre := xs.map fun (x, p, v) =>
    s!"∀ {x} : {p.lean}," ++ (match v with | some v => s!" {(v.real module).prop 26} →" | none => "")
  " ".intercalate (pre ++ [s!"{applied s!"{f}'" (xs.map (·.1))} = pure ({applied f (xs.map (·.1))})"])

/-- The pure version of the function `f` of type `t`, as code sees it. -/
private def pureVersion (f : String) (t : Ty) : String :=
  let ys := t.uncurry.1.zipIdx.map fun (_, i) => s!"x'{i + 1}"
  s!"(fun {" ".intercalate ys} => pure ({applied f ys}))"

/-- The code of a routine, given functions for its parameters that may fail. -/
private def Signature.runWith (module : String) (sig : Signature) : String :=
  applied s!"{module}.{sig.name}" (sig.params.map fun (x, t) => if t matches .fn .. then s!"{x}'" else x)

/-- What a statement of correctness says of a routine's code. -/
private def Signature.returns (module : String) (sig : Signature) (post : String) : String :=
  if sig.higherOrder then s!"Leafel.ReturnsBoth ({sig.runWith module}) ({sig.run module}) fun result => {post}"
  else s!"Leafel.Returns ({sig.run module}) fun result => {post}"

/-- The function to give for a parameter of type `declared` of the routine called, in place of
`a`, and the proof that it agrees with the pure one. With `pure_`, a parameter of the caller
is given as its pure version. -/
private def functionArg (module : String) (recs : List CheckedRecord) (rs : List CheckedRoutine)
    (declared : Ty) (a : Pure) (pure_ : Bool) : String × String :=
  let theirs := agreeOn recs declared
  let ws := theirs.zipIdx.filterMap fun ((_, _, v), i) => v.map fun _ => (i, s!"w'{i + 1}")
  let binders := theirs.zipIdx.flatMap fun ((x, _, _), i) => x :: (ws.lookup i).toList
  let proof (body : String) := s!"(fun {" ".intercalate binders} => {body})"
  -- A proof that argument `i`, of type `t`, is valid.
  let validArg (i : Nat) (t : Ty) := (ws.lookup i).getD (trivialProof recs t)
  match a with
  | .var f ft =>
    if pure_ then (pureVersion f ft, proof "rfl") else
    let ours := agreeOn recs ft
    (s!"{f}'", proof (applied s!"a'{f}" (ours.zipIdx.flatMap fun ((x, t, v), i) =>
      x :: if v.isSome then [validArg i t] else [])))
  | .routine g gty =>
    let gsig := ((rs.find? (·.sig.name == g)).map (·.sig)).getD default
    let τ := (gsig.ty.unify [] gty).getD []
    let types := gsig.typeNames.map fun x => paren true ((τ.lookup x).getD (.var x)).lean
    let ips := gty.uncurry.1
    let valid := gsig.params.zipIdx.filterMap fun ((_, t), i) =>
      (t.validity recs (.var "x" t)).map fun _ => validArg i (ips.getD i .int)
    (s!"{module}.{g}", proof s!"({applied s!"e'{g}" (types ++ theirs.map (·.1) ++ valid)}).1")
  | _ => ("_", "(by assumption)")

/-- What a fact about all calls to the function is about: its types, its parameters, and its
`requires`. `binders` names them in a `fun`, and `given` applies a fact to them. -/
private def Subject.binders (recs : List CheckedRecord) (s : Subject) : List String :=
  s.routine.sig.typeNames.flatMap ([·, "_", "_"]) ++ paramNames s.routine.sig ++ s.routine.sig.validNames recs ++
    (s.routine.sig.requires.zipIdx 1).map fun (_, i) => s!"h'{i}"
private def Subject.given (recs : List CheckedRecord) (s : Subject) : List String :=
  s.routine.sig.typeNames ++ paramNames s.routine.sig ++ s.routine.sig.validNames recs ++
    (s.routine.sig.requires.zipIdx 1).map fun (_, i) => s!"h'{i}"

/-- What `c'f` says of the function, or `k'f`. A routine that takes functions is given
the pure ones. -/
private def Subject.result (recs : List CheckedRecord) (s : Subject) (h : String) : String :=
  let sig := s.routine.sig
  let pure_ := sig.functionParams.flatMap fun (f, t) =>
    let binders := (agreeOn recs t).flatMap fun (x, _, v) => x :: if v.isSome then ["_"] else []
    [pureVersion f t, s!"(fun {" ".intercalate binders} => rfl)"]
  let c := s!"({applied s!"{h}'{sig.name}" (s.given recs ++ pure_)})"
  if sig.higherOrder then s!"(Leafel.ReturnsBoth.snd {c})" else c

/-- `c'f` applied, given what a fact about all calls to it is about. -/
private def Subject.returns (recs : List CheckedRecord) (s : Subject) : String :=
  s!"have h' := Leafel.Yields.value.returns {s.result recs "c"}; h'"

/-- Steps that establish `Subject.known` for the real function: `e'f` says that the code of
`f` computes it and meets its contract, `b'f` that it does what the body says, and `l'f'1'1`
and so on are the laws. This uses `c'f`, which says that `f` is correct, and `l'f`. -/
private def Subject.establish (module : String) (recs : List CheckedRecord) (s : Subject) : Array String :=
  let sig := s.routine.sig
  let f := sig.name
  let real := Pure.real module
  let self := sig.run module
  let value := real (s.routine.body.value [])
  let returns := sig.always recs (which := real) fun app =>
    s!"{self} = pure {(real app).term 1024} ∧ {conj ((sig.ensured recs).map fun q => (real q).prop 36)}"
  let laws := s.routine.laws.zipIdx 1 |>.map fun (law, i) =>
    tuple ((law.paths.zipIdx 1).map fun (_, j) => s!"l'{f}'{i}'{j}")
  let types := sig.typeNames
  -- The routine at the types in scope.
  let at_ (g : String) := applied g (types.map fun x => s!"({x} := {x})")
  #[s!"have e'{f} : {returns} :=",
    -- Without the `have`, Lean might run the code to make the types match.
    s!"  fun {" ".intercalate (s.binders recs)} => {s.returns recs}"] ++
  -- Only a routine whose arguments are all valid is the same as a pure function.
  (if !s.passed || !sig.passedPure recs then #[] else
    let xs := " ".intercalate (paramNames sig)
    let generic := if types.isEmpty then "" else s!"∀ {" ".intercalate (implicitTypes types)}, "
    #[s!"have p'{f} : {generic}{at_ s!"{module}.{f}"} = fun {xs} => pure ({at_ s!"{module}.{f}.Value"} {xs}) := by",
      -- Any meaning of validity will do, and with this one every value is valid.
      let trivial := String.join (types.map fun x => s!"letI : Leafel.Valid {x} := Leafel.Valid.trivial {x}; ")
      let valid := (sig.params.filter fun (_, t) => (t.validity recs (.var "x" t)).isSome).map fun (_, t) => trivialProof recs t
      s!"  {if types.isEmpty then "" else s!"{applied "intro" (types.flatMap ([·, "_"]))}; "}{trivial}funext {xs}; exact ({applied s!"e'{f}" (types ++ paramNames sig ++ valid)}).1"]) ++
  (if !s.open_ then #[] else if s.computes then
    #[s!"have b'{f} : {sig.always recs (which := real) fun app => s!"{(real app).term 51} = {value.term 51}"} :=",
      s!"  fun {" ".intercalate (s.binders recs)} => Leafel.Returns.computes {s.result recs "k"} ({applied s!"e'{f}" (s.given recs)}).1"]
  else
    let params := premises (types.map .type ++ sig.params.map fun (x, t) => .var x t)
    #[s!"have y'{f} : {" ".intercalate params} Leafel.Yields ({self}) {value.term 1024} := by",
      s!"  {applied "intro" (types.flatMap ([·, "_", "_"]) ++ paramNames sig)}",
      s!"  unfold {module}.{f}"] ++ indent (s.routine.body.yields module []) ++
    #[s!"have b'{f} : {sig.always recs (which := real) fun app => s!"{(real app).term 51} = {value.term 51}"} :=",
      s!"  fun {" ".intercalate (s.binders recs)} => {applied s!"y'{f}" (types ++ paramNames sig)} _ ({applied s!"e'{f}" (s.given recs)}).1"]) ++
  if s.lawful then #[s!"have {tuple laws} := l'{f}"] else #[]

/-- The real function and the proofs of what is known about it, to apply a theorem to. -/
private def Subject.args (module : String) (recs : List CheckedRecord) (s : Subject) : List String :=
  let sig := s.routine.sig
  let f := sig.name
  let qs := ((sig.ensured recs).zipIdx 1).map fun (_, i) => s!"q'{i}"
  s!"{module}.{f}.Value" :: (if s.open_ then [s!"b'{f}"] else []) ++
  qs.map (fun q => s!"(fun {" ".intercalate (s.binders recs)} => have {tuple qs} := ({applied s!"e'{f}" (s.given recs)}).2; {q})") ++
  if s.lawful then (s.routine.laws.zipIdx 1).flatMap fun (law, i) =>
    (law.paths.zipIdx 1).map fun (_, j) => s!"l'{f}'{i}'{j}" else []

/-- What a soundness proof relies on: the name of each hypothesis, and what it says. -/
private def hypotheses (callees : List String) (ss : List Subject) : List (String × String) :=
  ((callees ++ ss.map (·.routine.sig.name)).eraseDups.map fun f => (s!"c'{f}", s!"{f}.Correct")) ++
  (ss.filter (·.lawful)).map (fun s => (s!"l'{s.routine.sig.name}", s!"{s.routine.sig.name}.Lawful")) ++
  (ss.filter (·.computes)).map fun s => (s!"k'{s.routine.sig.name}", s!"{s.routine.sig.name}.Computes")

/-- The other routines that must be correct for `r` to be correct and obey its laws. -/
def CheckedRoutine.reliesOn (recs : List CheckedRecord) (rs : List CheckedRoutine) (r : CheckedRoutine) : List String :=
  (r.callees ++ (r.subjects recs rs ++ r.lawSubjects recs rs r.laws).map (·.routine.sig.name)).eraseDups.filter (· != r.sig.name)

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
  -- The parameters, that they are valid, and the `requires`.
  let valid := ((rest.drop r.sig.params.length).takeWhile (· matches .validity ..)).length
  let (params, here) := rest.splitAt (r.sig.params.length + valid + r.sig.requires.length)
  let functions ← read
  let common := if measured
    then premises (functions ++ types) ++ [s!"∃ measure : {measureTy r.sig},"] ++ premises params
    else premises (functions ++ types ++ params)
  let i := (os.findIdx? (·.name == name)).getD os.size
  let o := os[i]?.getD { owner := r.sig.name, name, kind, pos := clausePos, description,
                         common, paths := #[] }
  let o := { o with paths := o.paths.push { pos, note, premises := premises here, goal } }
  set (if i < os.size then os.set! i o else os.push o, n)
  return s!"({applied (o.pathHyp o.paths.size) ((here.filter (·.shown)).map (·.name))})"

/-- Record that the calls in a contract must be allowed. Nothing else depends on this. -/
private def obligeCalls (r : CheckedRoutine) (known : Array Known) (p : Spec) : G Unit := do
  for d in p.duties do
    discard <| oblige r s!"calls_{d.routine}.{d.clause}" .requires d.pos
      s!"`{r.sig.name}` calls `{d.routine}`, which requires `{d.text}`" d.pos s!"the call to `{d.routine}`" known d.prop.prop

/-- The fact that `x` is valid, if it is anything. -/
private def Known.validityOf (known : Array Known) (x : String) : Option String :=
  known.findSome? fun | .validity y n .. => if x == y then some n else none | _ => none

/-- A proof that the function `a` takes valid arguments to valid results, for a parameter
whose type was declared `declared`, in a routine of `rs`. -/
private def functionValidity (recs : List CheckedRecord) (rs : List CheckedRoutine)
    (known : Array Known) (declared : Ty) (a : Pure) : String :=
  let relevant (t : Ty) := (t.validity recs (.var "x" t)).isSome
  let (dps, _) := declared.uncurry
  let (ips, ir) := a.ty.uncurry
  let xs := (List.range dps.length).map fun i => s!"x'{i + 1}"
  let hs := (premised recs declared).zipIdx.filterMap fun (p, i) => if p then some (i, s!"w'{i + 1}") else none
  let body := match a with
    | .var f ft =>
      match Known.validityOf known f with
      | some hf => applied hf ((premised recs ft).zipIdx.flatMap fun (pi : Bool × Nat) =>
          s!"x'{pi.2 + 1}" :: if pi.1 then [(hs.lookup pi.2).getD (trivialProof recs (ips.getD pi.2 .int))] else [])
      | none => trivialProof recs ir
    | .routine g gty =>
      match rs.find? (fun (x : CheckedRoutine) => x.sig.name == g) with
      | some gr =>
        let gsig := gr.sig
        let τ := (gsig.ty.unify [] gty).getD []
        let types := gsig.typeNames.map fun x => paren true ((τ.lookup x).getD (.var x)).lean
        let valid := gsig.params.zipIdx.filterMap fun (pt : (String × Ty) × Nat) =>
          if !relevant pt.1.2 then none else some ((hs.lookup pt.2).getD (trivialProof recs (ips.getD pt.2 .int)))
        let h := s!"(Leafel.Yields.value.returns ({applied s!"c'{g}" (types ++ xs ++ valid)}))"
        if relevant gsig.result then s!"{h}.2{if gsig.ensures.isEmpty then "" else ".1"}" else trivialProof recs ir
      | none => trivialProof recs ir
    | _ => "(by assumption)"
  let binders := xs.zipIdx.flatMap fun (x, i) => x :: ((hs.lookup i).toList)
  s!"(fun {" ".intercalate binders} => {body})"

/-- Walk every path through a routine's body, collecting obligations and writing
the matching steps of the soundness proof. `done` proves that the value at the
end of a path is acceptable. With `computes`, the proof also keeps track of what each
variable is and which way the code went, to show what the routine computes; the
obligations are the same. -/
private partial def walk (module : String) (recs : List CheckedRecord) (rs : List CheckedRoutine)
    (r : CheckedRoutine) (known : Array Known) (c : Core)
    (done : Array Known → Pos → Pure → G (Array String)) (computes : Bool := false) : G (Array String) := do
  let walk (known : Array Known) (c : Core) (done : Array Known → Pos → Pure → G (Array String)) :=
    walk module recs rs r known c done computes
  let real (p : Pure) := (p.real module).prop
  -- The code runs in step with its pure version.
  let both := r.sig.higherOrder
  let lemmas := if both then "Leafel.ReturnsBoth" else "Leafel.Returns"
  match c with
  | .ret pos p => return #[s!"refine {lemmas}.ret ?_"] ++ (← done known pos p)
  | .letIn x p k =>
    let h ← freshFact (equation x p)
    let (steps, v) ← sameAs known x p.ty h.name p
    return #["returns_let", s!"intro {x} {h.name}"] ++ steps ++
      (← walk (known ++ #[.var x p.ty, h, .defines h.name] ++ v) k done)
  | .assert p k =>
    obligeCalls r known p
    let proof ← oblige r p.name .assert p.pos s!"`{r.sig.name}` asserts `{p.text}`" p.pos
      "the assertion" known p.prop.prop
    let h ← freshFact (p.prop.prop 26)
    return #[s!"have {h.name} := {proof}"] ++ (← walk (known.push h) k done)
  | .ite c a b =>
    let h ← freshFact (c.prop 26)
    let h' ← freshFact ((Pure.not c).prop 26)
    return #[s!"refine {lemmas}.ite ?_ ?_"] ++
      bullet (#[s!"intro {h.name}"] ++ (← walk (known ++ #[h, .rule s!"ite_eq_left {h.name}"]) a done)) ++
      bullet (#[s!"intro {h'.name}"] ++ (← walk (known ++ #[h', .rule s!"ite_eq_right {h'.name}"]) b done))
  | .cases xs a x rest b =>
    let elem := match xs.ty with | .list t => t | t => t
    let h ← freshFact (Pure.bin .eq xs (.list elem [])).prop
    let h' ← freshFact (Pure.bin .eq xs (.bin .cons (.var x elem) (.var rest xs.ty))).prop
    -- The parts of a valid list are valid.
    let (steps, valid) ← match elem.validity recs (.var x elem), xs.ty.validity recs (.var rest xs.ty) with
      | some vx, some vr =>
        let hx ← freshValidity x vx
        let hr ← freshValidity rest vr
        let list := validProof module recs known xs
        pure (#[s!"have {hx.name} : {real vx} := Leafel.valid_head (P := {validLambda module recs elem}) {h'.name} {list}",
                s!"have {hr.name} : {real vr} := Leafel.valid_tail (P := {validLambda module recs elem}) {h'.name} {list}"],
              #[hx, hr])
      | _, _ => pure (#[], #[])
    return #["returns_match"] ++
      bullet (#[s!"intro {h.name}"] ++ (← walk (known ++ #[h, .rule h.name]) a done)) ++
      bullet (#[s!"intro {x} {rest} {h'.name}"] ++ steps ++
        (← walk (known ++ #[.var x elem, .var rest xs.ty, h', .rule h'.name] ++ valid) b done))
  | .omitted pos isNil _ =>
    let proof ← oblige r s!"omits.{if isNil then "nil" else "cons"}" .requires pos
      s!"`{r.sig.name}` omits the case `{omittedCase isNil}`, so it must be impossible" pos "the `match`" known "False"
    return #[s!"exact {proof}.elim"]
  | .join x t m k =>
    return #[s!"refine {lemmas}.{if k.returns x then "last" else "bind"}Join ?_"] ++ (← walk known m fun known _ p => do
      let h ← freshFact (equation x p)
      let (steps, v) ← sameAs known x t h.name p
      return #[s!"intro {x} {h.name}"] ++ steps ++
        (← walk (known ++ #[.var x t, h, .defines h.name] ++ v) k done))
  | .make pos x rec_ ts args k =>
    let rd := (recs.find? (·.name == rec_)).getD default
    let σ := (rd.fields.map (·.1)).zip args
    let mut proofs := []
    for c in rd.invariant do
      proofs := proofs ++ [← oblige r s!"makes_{rec_}.{c.name}" .requires pos
        s!"`{r.sig.name}` makes a `{rec_}`, which requires `{c.text}`" pos s!"the new `{rec_}`" known
        ((c.prop.instTypes (rd.types.zip ts)).subst σ).prop]
    let ty := Ty.record rec_ ts
    let h ← freshFact (equation x (.make rec_ ts args))
    let fields := (rd.fields.zip args).filterMap fun ((_, t), a) =>
      if (t.validity recs (.var "x" t)).isSome then some (validProof module recs known a) else none
    let (steps, valid) ← match ty.validity recs (.var x ty) with
      | some v =>
        let hv ← freshValidity x v
        let parts := fields ++ proofs
        let proof := if let [p] := parts then p else s!"⟨{", ".intercalate parts}⟩"
        pure (#[s!"have {hv.name} : {real v} := Leafel.valid_eq (P := {validLambda module recs ty}) {h.name} {proof}"], #[hv])
      | none => pure (#[], #[])
    return #["returns_let", s!"intro {x} {h.name}"] ++ steps ++
      (← walk (known ++ #[.var x ty, h, .defines h.name] ++ valid) k done)
  | .call pos x (.routine sig) args k =>
    let σ := (sig.params.map (·.1)).zip args
    let note := s!"the call to `{sig.name}`"
    let mut proofs := []
    for p in sig.requires do
      proofs := proofs ++ [← oblige r s!"calls_{sig.name}.{p.name}" .requires pos
        s!"`{r.sig.name}` calls `{sig.name}`, which requires `{p.text}`" pos note known (p.prop.subst σ).prop]
    -- The arguments are valid, as far as the routine's declared types say anything.
    let declared := ((rs.find? (·.sig.name == sig.name)).map (·.sig)).getD sig
    let valid := (declared.params.zip args).filterMap fun ((_, t), a) =>
      if (t.validity recs (.var "x" t)).isNone then none
      else if t matches .fn .. then some (functionValidity recs rs known t a)
      else some (validProof module recs known a)
    proofs := valid ++ proofs
    let value := (Callee.routine sig).value args
    let passed := args
    let args := args.map fun a => (a.real module).term 1024
    let mut callee := applied s!"c'{sig.name}" (sig.types.map Ty.showArg)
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
    let mut slots := facts.map (·.name)
    -- The result is valid, if the routine as declared says so.
    if (declared.result.validity recs (.var "x" declared.result)).isSome then
      match sig.result.validity recs (.var x sig.result) with
      | some v =>
        let h ← freshValidity x v
        facts := h :: facts
        slots := h.name :: slots
      | none => slots := "_" :: slots
    -- A proof of what a routine computes knows what it computes itself, for each call.
    if computes && sig.name == r.sig.name then slots := "_" :: if slots.isEmpty then ["_"] else slots
    let mut pattern := if slots.isEmpty then "_" else tuple slots
    -- Whether the theorems know the routine as a function, and so what its result is.
    let subject := (← read).any (·.name == sig.name)
    let mut defined := #[]
    if subject || computes then
      let h ← freshFact (equation x value)
      pattern := tuple (h.name :: if slots.isEmpty then ["_"] else slots)
      if subject then facts := h :: facts
      defined := #[Known.defines h.name]
    let subject := subject || computes
    if declared.higherOrder then
      -- The routine is given functions that agree with pure ones, and computes the same as with those.
      let fns := (declared.params.zip passed).filter (·.1.2 matches .fn ..)
      let given (pure_ : Bool) := s!"({applied callee (args ++ proofs ++ fns.flatMap fun ((_, t), a) =>
        let (f, h) := functionArg module recs rs t a pure_; [f, h])})"
      call := if both then s!"(Leafel.ReturnsBoth.{if subject then "transValue" else "trans"} {given false} {given true})"
        else s!"(Leafel.ReturnsBoth.{if subject then "valueFst" else "fst"} {given false})"
    else
      if subject then call := s!"(Leafel.Returns.value {call})"
      if both then call := s!"(Leafel.ReturnsBoth.of {call})"
    after x call pattern (known ++ #[.var x sig.result] ++ facts ++ defined) k
  | .call _ x (.param f t result) args k =>
    let h ← freshFact (equation x (.app (.var f t) result args))
    let (steps, valid) ← match result.validity recs (.var x result), Known.validityOf known f with
      | some v, some hf =>
        let hv ← freshValidity x v
        let fact := applied hf ((args.zip (premised recs t)).flatMap fun (a, p) =>
          (a.real module).term 1024 :: if p then [validProof module recs known a] else [])
        pure (#[s!"have {hv.name} : {real v} := Leafel.valid_eq (P := {validLambda module recs result}) {h.name} ({fact})"], #[hv])
      | _, _ => pure (#[], #[])
    let agree := applied s!"a'{f}" ((args.zip (agreeOn recs t)).flatMap fun (a, (_, _, v)) =>
      (a.real module).term 1024 :: if v.isSome then [validProof module recs known a] else [])
    after x s!"(Leafel.ReturnsBoth.apply ({agree}))" h.name (known ++ #[.var x result, h, .defines h.name] ++ valid) k steps
  | .call pos x f args k =>
    let (name, op) := if f matches .div then ("div", Op.div) else ("mod", Op.mod)
    let [a, b] := args | return #[]
    let proof ← oblige r s!"calls_{name}.nonzero" .requires pos
      s!"`{r.sig.name}` uses `{op.lean}`, which requires a nonzero divisor" pos
      s!"the division by `{b.term}`" known (Pure.bin .ne b (.int 0)).prop
    let h ← freshFact (equation x (.bin op a b))
    let call := s!"(Leafel.{name}_returns {proof})"
    after x (if both then s!"(Leafel.ReturnsBoth.of {call})" else call) h.name (known ++ #[.var x .int, h, .defines h.name]) k
where
  /-- Carry on after a call that binds `x`. -/
  after (x callee pattern : String) (known : Array Known) (k : Core) (steps : Array String := #[]) : G (Array String) := do
    let lemmas := if r.sig.higherOrder then "Leafel.ReturnsBoth" else "Leafel.Returns"
    return #[s!"refine {lemmas}.{if k.returns x then "last" else "bind"} {callee} ?_", s!"intro {x} {pattern}"] ++ steps ++
      (← walk module recs rs r known k done computes)
  /-- `x`, of type `t`, is valid because `h` says it is `p`. Nobody needs to see that. -/
  sameAs (known : Array Known) (x : String) (t : Ty) (h : String) (p : Pure) : G (Array String × Array Known) := do
    let some v := t.validity recs (.var x t) | return (#[], #[])
    let hv ← freshValidity x v false
    return (#[s!"have {hv.name} : {(v.real module).prop} := Leafel.valid_eq (P := {validLambda module recs t}) {h} {validProof module recs known p}"], #[hv])

/-- That the result is valid, and satisfies `ensures`. -/
private def postcondition (module : String) (recs : List CheckedRecord) (sig : Signature) : String :=
  let valid := (sig.resultValidity recs (.var "result" sig.result)).toList
  conj ((valid ++ sig.ensures.map (·.prop)).map fun p => (p.real module).prop 36)

/-- What a routine that takes functions is given in its code, and that it agrees with what
its theorems are about. -/
private def Signature.given (module : String) (recs : List CheckedRecord) (sig : Signature) : List String :=
  sig.functionParams.map fun (f, t) => s!"∀ {f}' : {codeTy t}, ({agreement module recs f t}) →"

/-- `∀ params, valid → requires → ... →` the routine returns a valid result satisfying `ensures`,
or `post` if there is one. -/
private def CheckedRoutine.correct (module : String) (recs : List CheckedRecord) (r : CheckedRoutine)
    (post : Option String := none) : Array String :=
  let sig := r.sig
  (premises (sig.typeNames.map .type ++ sig.params.map (fun (x, t) => .var x t) ++
    (sig.validity recs).map (fun (_, v) => .fact "" ((v.real module).prop 26)) ++
    sig.requires.map fun p => .fact "" ((p.prop.real module).prop 26)) ++ sig.given module recs).toArray ++
  #[if let some post := post then sig.returns module post
    else if sig.higherOrder then sig.returns module (postcondition module recs sig)
    else s!"∃ result, {sig.run module} = pure result ∧ {postcondition module recs sig}"]

/-! ## What a routine computes

A law sees the body of a routine as an equation, which has to be true of the code. Usually
it follows from the shape of the code alone. But a call that passes a routine that is
correct only for valid arguments, such as one that takes a record, computes what the body
says only where the call is allowed. Then the equation follows from a proof that walks the
code as the proof of correctness does, with the same theorems, and also shows that the result
is what the body says. -/

/-- The result is what the body says, and satisfies the contract. -/
private def CheckedRoutine.computed (module : String) (recs : List CheckedRecord) (r : CheckedRoutine) : String :=
  s!"result = {((r.body.value []).real module).term 51} ∧ {postcondition module recs r.sig}"

/-- A proof that the value `p` at the end of a path is what the body says: replace each
variable with its definition, and choose the branches that the path took. -/
private def computedProof (known : Array Known) : String :=
  let defs := known.filterMap fun | .defines h => some h | _ => none
  let rules := known.filterMap fun | .rule r => some r | _ => none
  let steps := (if defs.isEmpty then #[] else #[applied "subst" defs.toList]) ++
    #[s!"(try simp only [{", ".intercalate rules.toList}])", "(try rfl)"]
  s!"(by {"; ".intercalate steps.toList})"

/-- The theorems about a routine, and the proof that they make it correct. Routines
get their full names here, since a clause may be named after one. With `computes`, the
proof is that the code computes what the body says, from the same theorems. -/
private def CheckedRoutine.prove (module : String) (recs : List CheckedRecord) (rs : List CheckedRoutine) (r : CheckedRoutine)
    (computes : Bool := false) : Array Obligation × Array String :=
  let sig := r.sig
  let post := if computes then r.computed module recs else postcondition module recs sig
  let ss := r.subjects recs rs
  let setup := ss.toArray.flatMap (·.establish module recs) ++
    if sig.types.isEmpty then #[] else #[applied "intro" (sig.typeNames.flatMap ([·, "_", "_"]))]
  let self := s!"{module}.{sig.name}"
  let go : G (Array String) := do
    let valid ← (sig.validity recs).mapM fun (x, v) => freshValidity x v
    let pres ← sig.requires.mapM fun p => freshFact (p.prop.prop 26)
    let known := sig.typeNames.map Known.type ++ (sig.params.map fun (x, t) => Known.var x t) ++ valid ++ pres
    let body ← walk module recs rs r known.toArray r.body (computes := computes) fun known pos p => do
      let proofs ← sig.ensures.mapM fun q =>
        oblige r q.name .ensures q.pos s!"`{sig.name}` ensures `{q.text}`" pos "this result" known
          (q.prop.subst [("result", p)]).prop
      let valid := if (sig.result.validity recs p).isSome then [validProof module recs known p] else []
      if computes then
        return #[s!"exact ⟨{computedProof known}, {tuple (valid ++ proofs)}⟩"]
      return #[s!"exact {tuple (valid ++ proofs)}"]
    sig.requires.forM (obligeCalls r known.toArray)
    let resultValid := ((sig.resultValidity recs (.var "result" sig.result)).map fun v =>
      Known.validity "result" "_" v).toList
    let after := known ++ [.var "result" sig.result] ++ resultValid ++ sig.ensures.map fun q => .fact "" (q.prop.prop 26)
    sig.ensures.forM (obligeCalls r after.toArray)
    let xs := sig.params.map (·.1)
    let vs := valid.map (·.name)
    let shown := (valid.filter (·.shown)).map (·.name)
    let hs := pres.map (·.name) ++ sig.functionParams.flatMap fun (f, _) => [s!"{f}'", s!"a'{f}"]
    let functions := ss.flatMap (·.args module recs) ++ sig.typeNames
    -- Split each theorem into its paths. The measure has been chosen already.
    let split := (← get).1.map fun o =>
      let parts := (List.range o.paths.size).map fun i => o.pathHyp (i + 1)
      s!"have {tuple parts} := {applied o.hyp ((if o.kind == .terminates then [] else functions) ++ xs ++ shown ++ pres.map (·.name))}"
    let steps := split ++ #[s!"unfold {self}"] ++ body
    if !r.recursive then
      return setup ++ (if (xs ++ vs ++ hs).isEmpty then #[] else #[applied "intro" (xs ++ vs ++ hs)]) ++
          #[s!"show {sig.returns module post}"] ++ steps
    -- Induction on the measure.
    let size := applied "measure'" xs
    let conditions := (sig.validity recs).map (fun (_, v) => s!"{(v.real module).prop 26} →") ++
      sig.requires.map (fun p => s!"{(p.prop.real module).prop 26} →") ++ sig.given module recs
    return setup ++ #[s!"obtain ⟨measure', o'terminates⟩ := {applied "o'terminates" functions}",
        s!"suffices main' : ∀ k' : Nat, {" ".intercalate (sig.params.map fun (x, t) => s!"∀ {x} : {t.lean},")} {size} < k' →",
        s!"    {" ".intercalate conditions} {sig.returns module post} from",
        s!"  {if xs.isEmpty then "" else s!"fun {" ".intercalate xs} => "}{applied "main' _" xs} (Nat.lt_succ_self _)",
        "intro k'",
        "induction k' with",
        s!"| zero => {applied "intro" (xs ++ ["k'lt"])}; exact (Nat.not_lt_zero _ k'lt).elim",
        "| succ k' ih' =>",
        s!"  {applied "intro" (xs ++ ["k'lt"] ++ vs ++ hs)}"] ++ indent steps
  let (proof, os, _) := (go.run (ss.flatMap (·.known recs))).run (#[], 0)
  let hyps := os.map (fun o => s!"({o.hyp} : {module}.{o.name})") ++
    ((hypotheses r.callees ss).map fun (h, p) => s!"({h} : {module}.{p})").toArray
  let (name, goal) := if computes then ("computes", "Computes") else ("sound", "Correct")
  (os, #[s!"theorem {sig.name}.{name}"] ++ indent (indent hyps) ++ #[s!"    : {self}.{goal} := by"] ++
    indent proof)

/-! ## Laws -/

/-- The theorem for a law. -/
private def CheckedRoutine.lawObligation (recs : List CheckedRecord) (rs : List CheckedRoutine) (r : CheckedRoutine) (law : Spec) : Obligation :=
  { owner := r.sig.name, name := s!"{r.sig.name}.{law.name}", kind := .satisfies, pos := law.pos,
    description := s!"`{r.sig.name}` satisfies `{law.text}`"
    common := premises ((r.lawSubjects recs rs [law]).flatMap (·.known recs)), paths := (law.paths.map (·.1)).toArray }

/-- The laws, about what the code computes. -/
private def CheckedRoutine.lawful (module : String) (r : CheckedRoutine) : Array String :=
  #[conj <| r.laws.map fun law => match law.paths with
    | [(_, p)] => (p.real module).prop 36
    | ps => s!"({conj (ps.map fun (_, p) => s!"({(p.real module).prop})")})"]

/-- The proof that the theorems for a routine's laws make them true of the code. -/
private def CheckedRoutine.proveLawful (module : String) (recs : List CheckedRecord) (rs : List CheckedRoutine) (r : CheckedRoutine) : Array String :=
  let ss := r.lawSubjects recs rs r.laws
  let laws := r.laws.map fun law =>
    applied (r.lawObligation recs rs law).hyp <| (r.lawSubjects recs rs [law]).flatMap fun s =>
      s.args module recs
  let hyps := r.laws.map (fun law => s!"({(r.lawObligation recs rs law).hyp} : {module}.{r.sig.name}.{law.name})") ++
    (hypotheses [] ss).map fun (h, p) => s!"({h} : {module}.{p})"
  #[s!"theorem {r.sig.name}.lawful"] ++ indent (indent hyps.toArray) ++
    #[s!"    : {module}.{r.sig.name}.Lawful := by"] ++
    indent ((ss.toArray.flatMap (·.establish module recs)).push s!"exact {tuple laws}")

/-! ## Records

An invariant may call routines that have a `requires`, as a contract may, and the calls must
be allowed. That is up to the record, which has theorems of its own: they are about any fields
that are valid and satisfy the invariant, and know the routines called by their contracts and
laws. Nothing else depends on them, as with the calls in a contract. -/

/-- The functions in the theorems about a record: those that its invariant calls, and those
that say which of its fields are valid. -/
private def CheckedRecord.subjects (recs : List CheckedRecord) (rs : List CheckedRoutine) (rd : CheckedRecord) : List Subject :=
  Leafel.subjects recs rs "" (rd.invariant.flatMap (·.functions) ++ rd.fields.flatMap (·.2.invariantRoutines recs)) []

/-- The other routines that must be correct for the theorems about a record to mean anything. -/
def CheckedRecord.reliesOn (recs : List CheckedRecord) (rs : List CheckedRoutine) (rd : CheckedRecord) : List String :=
  (rd.subjects recs rs).map (·.routine.sig.name)

/-- The theorems that the calls in a record's invariant are allowed: one for each clause of
each routine's `requires`, as in a contract. -/
def CheckedRecord.obligations (recs : List CheckedRecord) (rs : List CheckedRoutine) (rd : CheckedRecord) : Array Obligation := Id.run do
  let duties := rd.invariant.flatMap (·.duties)
  if duties.isEmpty then return #[]
  let ss := rd.subjects recs rs
  -- The fields are variables, renamed where a function has the same name.
  let rec rename (fuel : Nat) (x : String) : String := match fuel with
    | 0 => x
    | fuel + 1 => if ss.any (·.routine.sig.name == x) then rename fuel (x ++ "'") else x
  let fields := rd.fields.map fun (f, t) => (f, rename (ss.length + 1) f, t)
  let σ := fields.map fun (f, y, t) => (f, Pure.var y t)
  let common := premises <| ss.flatMap (·.known recs) ++ rd.types.map Known.type ++
    fields.map (fun (_, y, t) => Known.var y t) ++
    fields.filterMap (fun (_, y, t) => (t.validity recs (.var y t)).map (Known.validity y "" ·)) ++
    rd.invariant.map fun c => Known.fact "" ((c.prop.subst σ).prop 26)
  let mut out : Array Obligation := #[]
  for d in duties do
    let name := s!"{rd.name}.calls_{d.routine}.{d.clause}"
    let path : Path := { pos := d.pos, note := s!"the call to `{d.routine}`", premises := [], goal := (d.prop.subst σ).prop }
    match out.findIdx? (·.name == name) with
    | some i => out := out.modify i fun o => if o.paths.any (·.goal == path.goal) then o else { o with paths := o.paths.push path }
    | none =>
      let description := s!"the invariant of `{rd.name}` calls `{d.routine}`, which requires `{d.text}`"
      out := out.push { owner := rd.name, name, kind := .requires, pos := d.pos, description, common, paths := #[path] }
  return out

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
  let valid := p.types.map fun x => s!"[Leafel.Valid {x}]"
  lines #[s!"abbrev {applied s!"Predicate.{p.name}" (typeBinders p.types ++ valid)} {binders p.params} : Prop :=", s!"  {p.body.prop}"]

/-- What it takes for a record to be valid, for type parameters that stand for it. With type
parameters of its own, it depends on what it takes for values of those to be valid. -/
private def CheckedRecord.instance (module : String) (recs : List CheckedRecord) (rd : CheckedRecord) : String :=
  let ty := Ty.record rd.name (rd.types.map .var)
  let body := match ty.validity recs (.var "x" ty) with
    | some p => s!"fun x => {((p.real module).prop)}"
    | none => "fun _ => True"
  -- What a generic routine returns, as a function, needs a value of each type.
  let nonempty := if (ty.invariantRoutines recs).isEmpty then [] else rd.types.map fun x => s!"[Nonempty {x}]"
  let types := if rd.types.isEmpty then "" else
    s!"{" ".intercalate (typeBinders rd.types ++ nonempty ++ rd.types.map fun x => s!"[Leafel.Valid {x}]")} "
  lines #[s!"/-- What it takes for a `{rd.name}` to be valid. -/",
    s!"noncomputable instance {types}: Leafel.Valid {Ty.showArg ty} := ⟨{body}⟩"]

def generate (module : String) (source : CheckedFile) : Output := Id.run do
  let rs := source.routines
  let recs := source.records
  let file (what : String) (imports : List String) (body : List String) (options : List String := []) : String :=
    "\n\n".intercalate <|
      [s!"-- {what}\n-- Generated by `leafel gen` from src/{module}.leafel. Do not edit.",
       "\n".intercalate (imports.map ("import " ++ ·)), s!"namespace {module}",
       "\n".intercalate ("set_option linter.unusedVariables false" :: options)] ++ body ++ [s!"end {module}\n"]
  let proved := rs.map fun r => (r, r.prove module recs rs)
  -- Routines whose bodies laws see, but only through what they compute.
  let computing := rs.filter fun f => rs.any fun r =>
    (r.lawSubjects recs rs r.laws).any fun s => s.computes && s.routine.sig.name == f.sig.name
  let computes (r : CheckedRoutine) : List String :=
    if !computing.any (·.sig.name == r.sig.name) then [] else
    [statement s!"`{r.sig.name}` computes what its body says, and satisfies its contract."
      s!"{r.sig.name}.Computes" (r.correct module recs (some (r.computed module recs))),
     lines (r.prove module recs rs (computes := true)).2]
  let recordObligations := recs.map fun rd => (rd, rd.obligations recs rs)
  let functions := rs.flatMap (fun r => (r.subjects recs rs ++ r.lawSubjects recs rs r.laws).map (·.routine.sig.name)) ++
    recs.flatMap fun rd => (Ty.record rd.name (rd.types.map .var)).invariantRoutines recs
  let laws (r : CheckedRoutine) : List Obligation := r.laws.map (r.lawObligation recs rs)
  -- Records go where they were declared, among the routines.
  let code := (List.range (rs.length + 1)).flatMap fun i =>
    (recs.filter (·.after == i)).map (lines ·.code) ++ (rs[i]?.map fun r => lines (r.code recs)).toList
  -- Predicates and the validity of records go where they were declared, before routine `i`:
  -- a predicate may be about a record, and an invariant may use predicates and routines.
  let declaredBefore (i : Nat) : List String :=
    let ps := (source.predicates.filter (·.after == i)).map fun p => (p.index, p.lean)
    let vs := (recordObligations.filter (·.1.after == i)).map fun (rd, os) =>
      let theorems := os.toList.map fun (o : Obligation) => statement o.description o.name o.statement
      (rd.index, "\n\n".intercalate (rd.instance module recs :: theorems))
    ((ps ++ vs).mergeSort (·.1 ≤ ·.1)).map (·.2)
  let combine (r : CheckedRoutine) (goal how : String) (os : List Obligation) (hs : List (String × String)) : String :=
    let self := s!"{module}.{r.sig.name}"
    s!"theorem {self}.{goal}.proof : {self}.{goal} :=\n  " ++ applied s!"{self}.{how}"
      (os.map (s!"{module}.{·.name}.proof") ++ hs.map fun (_, p) => s!"{module}.{p}.proof") ++ "\n"
  return {
    code := file "The program." ["Leafel.Runtime"] code
    theorems := file "What has to be proved. `Correct` is the goal for each routine, and `Lawful` if it has laws; the rest are steps toward them."
      [s!"Generated.{module}.Code"] <| (proved.zipIdx.flatMap fun ((r, os, _), i) =>
        declaredBefore i ++
        (if functions.contains r.sig.name then
          [lines #[s!"/-- What `{r.sig.name}` returns, as a function. -/",
            s!"noncomputable abbrev {applied s!"{r.sig.name}.Value" (implicitTypes r.sig.typeNames)} {binders r.sig.params} : {r.sig.result.lean} :=",
            s!"  Leafel.value ({r.sig.run module})"]] else []) ++
        statement s!"`{r.sig.name}` returns a result, and the result satisfies its contract."
          s!"{r.sig.name}.Correct" (r.correct module recs) ::
        (os.map fun o => statement o.description o.name o.statement).toList ++
        (if r.laws.isEmpty then [] else
          [statement s!"The code of `{r.sig.name}` satisfies its laws." s!"{r.sig.name}.Lawful" (r.lawful module)]) ++
        (laws r).map fun o => statement o.description o.name o.statement) ++
        declaredBefore rs.length
    -- What a routine computes is shown with every branch the path took, needed or not.
    soundness := file "Proofs that the theorems about each routine make its code correct."
      (options := if computing.isEmpty then [] else ["set_option linter.unusedSimpArgs false"])
      [s!"Generated.{module}.Theorems", "Leafel.Soundness"] <| proved.flatMap fun (r, _, p) =>
        lines p :: computes r ++ if r.laws.isEmpty then [] else [lines (r.proveLawful module recs rs)]
    obligations := (proved.map fun (r, os, _) => os ++ (laws r).toArray).toArray.flatten ++
      (recordObligations.map (·.2)).toArray.flatten
    combined := String.join <| proved.flatMap fun (r, os, _) =>
      combine r "Correct" "sound" os.toList (hypotheses r.callees (r.subjects recs rs)) ::
      (if (computes r).isEmpty then [] else
        [combine r "Computes" "computes" os.toList (hypotheses r.callees (r.subjects recs rs))]) ++
      if r.laws.isEmpty then [] else
        [combine r "Lawful" "lawful" (laws r) (hypotheses [] (r.lawSubjects recs rs r.laws))]
    -- A record's theorems are goals themselves: there is nothing to combine them into.
    goals := (rs.flatMap fun r =>
      s!"{r.sig.name}.Correct" :: if r.laws.isEmpty then [] else [s!"{r.sig.name}.Lawful"]) ++
      recordObligations.flatMap fun (_, os) => os.toList.map (·.name) }

/-- A program that evaluates one expression, and tests the contracts of the calls in it. -/
def generateEval (module : String) (recs : List CheckedRecord) (e : Core) (t : Ty) : String :=
  lines <| #[s!"import Generated.{module}.Code", s!"open {module} in",
    "def main : IO UInt32 := Leafel.report (do"] ++ indent (indent (e.code recs "the expression" (test := true))) ++
    #[s!"  : {runTy t})", ""]

end Leafel
