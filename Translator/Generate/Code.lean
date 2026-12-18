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
def omittedCase (t : Ty) (ctor : String) : String :=
  t.pattern ctor (((t.ctors.lookup ctor).getD []).map (·.1))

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
      #[s!"| {xs.ty.pattern a.ctor a.vars} => do"] ++ indent (a.body.code gen who test)
  | .omitted _ t ctor _ => #[s!"Leafel.omitted {s!"{who} has no case for {omittedCase t ctor}".quote}"]
  | .make _ x r ts args k =>
    let value := Pure.make r ts args
    let tests := if !test then #[] else
      let rd := gen.record r
      rd.invariant.toArray.flatMap fun c =>
        testLines gen s!"{who} makes a {r}, which" "requires" (c.instTypes (rd.types.zip ts)) (rd.fields.map (·.1) |>.zip args)
    tests ++ #[s!"let {x} : {(Ty.record r ts).lean} := {value.code 0}"] ++ k.code gen who test
  | .join x t m k =>
    if !test && k.returns x then m.code gen who else
    #[s!"let {x} ← (do"] ++ indent (indent (m.code gen who test)) ++ #[s!"  : {runTy t})"] ++ k.code gen who test

def CheckedRoutine.code (gen : Gen) (r : CheckedRoutine) : Array String :=
  let sig := r.sig
  #[s!"def {applied sig.name (implicitTypes sig.typeNames ++ sig.params.map fun (x, t) => s!"({x} : {t.lean})")} : {runTy sig.result} := do"] ++
  indent (r.body.code gen sig.name) ++ (if r.recursive then #["partial_fixpoint"] else #[])

def CheckedRecord.code (rd : CheckedRecord) : Array String :=
  #[s!"structure {applied rd.name (rd.types.map fun x => s!"({x} : Type)")} where"] ++ rd.fields.toArray.map (fun (f, t) => s!"  {f} : {t.lean}") ++
    -- Functions have no test for equality.
    #[if rd.holdsFn then "  deriving Nonempty, Repr" else "  deriving Nonempty, DecidableEq, Repr"]

/-- A program that evaluates one expression, and tests the contracts of the calls in it. -/
def generateEval (gen : Gen) (e : Core) (t : Ty) : String :=
  lines <| #[s!"import Generated.{gen.module}.Code", s!"open {gen.module} in",
    "def main : IO UInt32 := Leafel.report (do"] ++ indent (indent (e.code gen "the expression" (test := true))) ++
    #[s!"  : {runTy t})", ""]

end Leafel
