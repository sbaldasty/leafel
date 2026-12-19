import Translator.Generate.Print

/-! The program: `Code.lean`, and the program that `leafel eval` runs. -/

namespace Leafel

open Text

private def Callee.code : Callee → String
  | .routine sig => sig.name
  | .param f .. => s!"{f}.run"
  | .div => "Leafel.div"
  | .mod => "Leafel.mod"

/-- Does this do nothing but return `x`? Then the step before it is the last. -/
def Core.returns (x : String) : Core → Bool
  | .ret _ (.var y _) => x == y
  | .assert _ k => k.returns x
  | _ => false

private def runTy (t : Ty) : String := s!"Leafel.Run {t.leanArg}"

/-- A step that tests a contract, if that is possible. -/
private def testLines (gen : Gen) (who kind : String) (s : Spec) (σ : List (String × Pure) := []) : Array String :=
  let p := s.prop.subst σ
  if p.testable (fnRecords gen.records) then #[s!"Leafel.check ({p.prop}) {(s!"{who} {kind} {s.text}").quote}"] else #[]

/-- The case `ctor` of a value of type `t`, as a message names it. -/
def omittedCase (gen : Gen) (t : Ty) (ctor : String) : String :=
  t.pattern ctor (((t.ctors gen.records |>.lookup ctor).getD []).map (·.1))

/-- A value in the code, where a routine that is a value is wrapped as one. With `typed`, it
says what its type is if Lean can't tell. -/
private def Pure.code (prec : Nat) (p : Pure) (typed := false) : String :=
  let p := p.renameRoutines id fnValue
  if typed then p.typed prec else p.term prec

/-- The code of `who`. With `test`, it tests its assertions, the contracts of what it
calls, and the invariants of the records it makes. Only `leafel eval` does that, and only
for the expression itself. -/
partial def Core.code (gen : Gen) (who : String) (test : Bool := false) : Core → Array String
  | .ret _ p => #[s!"pure {p.code 1024}"]
  | .call _ x f args k =>
    -- In a call to a generic routine, the arguments have to say what their types are.
    let generic := match f with | .routine sig => !sig.types.isEmpty | _ => false
    let call := applied f.code (args.map (·.code 1024 generic))
    let (before, after) : Array String × Array String := match test, f with
      | true, .routine sig =>
        let σ := (sig.params.map fun (p, _) => p).zip args
        (sig.requires.toArray.flatMap (testLines gen sig.name "requires" · σ),
         sig.ensures.toArray.flatMap (testLines gen sig.name "ensures" · (("result", .var x sig.result) :: σ)))
      | _, _ => (#[], #[])
    before ++ if !test && k.returns x then #[call] else #[s!"let {x} ← {call}"] ++ after ++ k.code gen who test
  | .letIn x p k => #[s!"let {x} : {p.ty.lean} := {p.code 0}"] ++ k.code gen who test
  | .assert p k => (if test then testLines gen who "asserts" p else #[]) ++ k.code gen who test
  | .ite c a b =>
    #[s!"if {c.prop} then do"] ++ indent (a.code gen who test) ++ #["else do"] ++ indent (b.code gen who test)
  | .cases xs arms =>
    #[s!"match {xs.code 0} with"] ++ arms.toArray.flatMap fun a =>
      #[s!"| {xs.ty.leanPattern a.ctor (a.vars.map (·.1))} => do"] ++ indent (a.body.code gen who test)
  | .omitted _ t ctor _ => #[s!"Leafel.omitted {s!"{who} has no case for {omittedCase gen t ctor}".quote}"]
  | .make _ x r c ts args k =>
    let value := Pure.make r c ts args
    let tests := if !test then #[] else
      let rd := gen.record r
      let form := (rd.forms.find? fun f => c.all (· == f.name)).getD default
      form.invariant.toArray.flatMap fun cl =>
        testLines gen s!"{who} makes a {c.getD r}, which" "requires" (cl.instTypes (rd.types.zip ts)) (form.fields.map (·.1) |>.zip args)
    tests ++ #[s!"let {x} : {(Ty.record r ts).lean} := {value.code 0}"] ++ k.code gen who test
  | .join x t m k =>
    if !test && k.returns x then m.code gen who else
    #[s!"let {x} ← (do"] ++ indent (indent (m.code gen who test)) ++ #[s!"  : {runTy t})"] ++ k.code gen who test

def CheckedRoutine.code (gen : Gen) (r : CheckedRoutine) : Array String :=
  let sig := r.sig
  #[s!"def {applied sig.name (implicitTypes sig.typeNames ++ sig.params.map fun (x, t) => s!"({x} : {t.lean})")} : {runTy sig.result} := do"] ++
  indent (r.body.code gen sig.name) ++ (if r.recursive then #["partial_fixpoint"] else #[])

/-- The test for equality of a variant type that contains itself in a list, which Lean doesn't
derive: one for the type and one for lists of it, each calling the other. -/
private def nestedDecEq (rd : CheckedRecord) (ty : Ty) : Array String :=
  let r := rd.name
  let insts := String.join (rd.types.map fun x => s!"\{{x} : Type} [DecidableEq {x}] ")
  let cmp (f : String) (t : Ty) : String :=
    if t == ty then s!"{r}.decEq' {f} {f}'" else if t == .list ty then s!"{r}.decEq'List {f} {f}'" else s!"decEq {f} {f}'"
  -- The fields, compared in turn.
  let chain (fields : List (String × Ty)) : Array String :=
    if fields.isEmpty then #["    isTrue rfl"] else
    (fields.zipIdx.toArray.flatMap fun ((f, t), i) => #[s!"    match {cmp f t} with",
      s!"    | isFalse h'{i} => isFalse (by intro e'; cases e'; exact h'{i} rfl)", s!"    | isTrue h'{i} =>"]) ++
    #[s!"    isTrue (by subst {" ".intercalate ((List.range fields.length).map (s!"h'{·}"))}; rfl)"]
  let pattern (c : CheckedCtor) (mark : String) := applied s!".{c.name}" (c.fields.map (·.1 ++ mark))
  let same := rd.ctors.toArray.flatMap fun c => #[s!"  | {pattern c ""}, {pattern c "'"} =>"] ++ chain c.fields
  let others := rd.ctors.toArray.flatMap fun c => (rd.ctors.filter (·.name != c.name)).toArray.map fun d =>
    s!"  | {applied s!".{c.name}" (c.fields.map fun _ => "_")}, {applied s!".{d.name}" (d.fields.map fun _ => "_")} => isFalse (by intro e'; cases e')"
  #["mutual", s!"def {r}.decEq' {insts}(a b : {ty.lean}) : Decidable (a = b) :=", "  match a, b with"] ++ same ++ others ++
    #[s!"def {r}.decEq'List {insts}(a b : List {ty.leanArg}) : Decidable (a = b) :=", "  match a, b with",
      "  | [], [] => isTrue rfl", "  | x :: rest, x' :: rest' =>"] ++ chain [("x", ty), ("rest", .list ty)] ++
    #["  | [], _ :: _ | _ :: _, [] => isFalse (by intro e'; cases e')", "end",
      s!"instance {insts}: DecidableEq {ty.leanArg} := {r}.decEq'", ""]

def CheckedRecord.code (rd : CheckedRecord) : Array String :=
  -- Functions have no test for equality.
  let derives := if rd.holdsFn then "  deriving Nonempty, Repr" else "  deriving Nonempty, DecidableEq, Repr"
  if rd.isVariant then
    let ty := Ty.record rd.name (rd.types.map .var)
    -- Lean doesn't derive a test for equality where the type contains itself in a list.
    let nested := rd.ctors.any (·.fields.any (·.2 == .list ty))
    let derives := if rd.holdsFn || nested then "  deriving Nonempty" else "  deriving Nonempty, DecidableEq"
    -- Values print as the source writes them, as in `Just Dot`.
    -- A part of the same type prints with the same function.
    let shown (c : CheckedCtor) : String :=
      if c.fields.isEmpty then s!"  | .{c.name}, _ => {c.name.quote}" else
      let parts := (s!"Std.Format.text {c.name.quote}" :: c.fields.map fun (f, t) =>
        if t == ty then s!"{rd.name}.repr' {f} max_prec"
        else if t == .list ty then
          s!"Std.Format.bracket \"[\" (Std.Format.joinSep ({f}.map ({rd.name}.repr' · 0)) (\",\" ++ Std.Format.line)) \"]\""
        else s!"reprArg {f}")
      s!"  | .{applied c.name (c.fields.map (·.1))}, prec => Repr.addAppParen (Std.Format.group (Std.Format.nest 2 (Std.Format.joinSep [{", ".intercalate parts}] Std.Format.line))) prec"
    let reprs := String.join (rd.types.map fun x => s!"\{{x} : Type} [Repr {x}] ")
    #[s!"inductive {applied rd.name (rd.types.map fun x => s!"({x} : Type)")} where"] ++
      rd.ctors.toArray.map (fun c => s!"  | {applied c.name (c.fields.map fun (f, t) => s!"({f} : {t.lean})")}") ++ #[derives, ""] ++
      (if nested && !rd.holdsFn then nestedDecEq rd ty else #[]) ++
      -- Through a list, the recursion isn't structural.
      #[s!"protected {if nested then "partial " else ""}def {rd.name}.repr' {reprs}: {ty.lean} → Nat → Std.Format"] ++
      rd.ctors.toArray.map shown ++
      #[s!"instance {reprs}: Repr {ty.leanArg} := ⟨{rd.name}.repr'⟩", "",
        "/-- A `match` in a contract, law or predicate, which `grind` unfolds. -/",
        s!"@[macro_inline] def {rd.name}.cases' {String.join (rd.types.map fun x => s!"\{{x} : Type} ")}\{α : Sort u} (x : {ty.lean}) {" ".intercalate (rd.ctors.map fun c => s!"({c.name} : {String.join (c.fields.map fun (_, t) => s!"{t.lean} → ")}α)")} : α :="] ++
      #["  match x with"] ++ rd.ctors.toArray.map (fun c =>
        s!"  | .{applied c.name (c.fields.map (·.1))} => {applied c.name (c.fields.map (·.1))}") ++
      #[s!"attribute [grind =] {rd.name}.cases'.eq_def",
        "-- Code tests a contract when each case can be tested.",
        s!"instance {String.join (rd.types.map fun x => s!"\{{x} : Type} ")}\{x : {ty.lean}} {" ".intercalate (rd.ctors.map fun c => s!"\{{c.name} : {String.join (c.fields.map fun (_, t) => s!"{t.lean} → ")}Prop}")} " ++
          " ".intercalate (rd.ctors.map fun c => if c.fields.isEmpty then s!"[Decidable {c.name}]" else
            s!"[∀ {" ".intercalate (c.fields.map (·.1))}, Decidable ({applied c.name (c.fields.map (·.1))})]") ++
          s!" : Decidable ({applied s!"{rd.name}.cases'" ("x" :: rd.ctors.map (·.name))}) :=",
        "  match x with"] ++ rd.ctors.toArray.map (fun c =>
        s!"  | .{applied c.name (c.fields.map (·.1))} => inferInstanceAs (Decidable {applied c.name (c.fields.map (·.1)) |> fun s => if c.fields.isEmpty then s else s!"({s})"})")
  else
  #[s!"structure {applied rd.name (rd.types.map fun x => s!"({x} : Type)")} where"] ++
    rd.fields.toArray.map (fun (f, t) => s!"  {f} : {t.lean}") ++ #[derives]

/-- A program that evaluates one expression, and tests the contracts of the calls in it. -/
def generateEval (gen : Gen) (e : Core) (t : Ty) : String :=
  lines <| #[s!"import Generated.{gen.module}.Code", s!"open {gen.module} in",
    "def main : IO UInt32 := Leafel.report (do"] ++ indent (indent (e.code gen "the expression" (test := true))) ++
    #[s!"  : {runTy t})", ""]

end Leafel
