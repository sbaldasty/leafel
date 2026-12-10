import Translator.Generate.Print

/-! The program: `Code.lean`, and the program that `leafel eval` runs. -/

namespace Leafel

private def Callee.code : Callee → String
  | .routine sig => sig.name
  | .param f .. => f
  | .div => "Leafel.div"
  | .mod => "Leafel.mod"

/-- Does this do nothing but return `x`? Then the step before it is the last. -/
def Core.returns (x : String) : Core → Bool
  | .ret _ (.var y _) => x == y
  | .assert _ k => k.returns x
  | _ => false

private def runTy (t : Ty) : String := s!"Leafel.Run {Ty.showArg t}"

/-- A step that tests a contract, if that is possible. -/
private def testLines (who kind : String) (s : Spec) (σ : List (String × Pure) := []) : Array String :=
  let p := s.prop.subst σ
  if p.testable then #[s!"Leafel.check ({p.prop}) {(s!"{who} {kind} {s.text}").quote}"] else #[]

def omittedCase (isNil : Bool) : String := if isNil then "[]" else "x :: rest"

/-- The code of `who`. With `test`, it tests its assertions, the contracts of what it
calls, and the invariants of the records it makes. Only `leafel eval` does that, and only
for the expression itself. -/
partial def Core.code (recs : List CheckedRecord) (who : String) (test : Bool := false) : Core → Array String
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
def codeTy (t : Ty) : String :=
  let (params, result) := t.uncurry
  if params.isEmpty then t.lean else " → ".intercalate (params.map (·.lean) ++ [runTy result])

def CheckedRoutine.code (recs : List CheckedRecord) (r : CheckedRoutine) : Array String :=
  let sig := r.sig
  #[s!"def {applied sig.name (typeBinders sig.typeNames ++ sig.params.map fun (x, t) => s!"({x} : {codeTy t})")} : {runTy sig.result} := do"] ++
  indent (r.body.code recs sig.name) ++ (if r.recursive then #["partial_fixpoint"] else #[])

def CheckedRecord.code (rd : CheckedRecord) : Array String :=
  #[s!"structure {applied rd.name (rd.types.map fun x => s!"({x} : Type)")} where"] ++ rd.fields.toArray.map (fun (f, t) => s!"  {f} : {t.lean}") ++
    #["  deriving Nonempty, DecidableEq, Repr"]

/-- A program that evaluates one expression, and tests the contracts of the calls in it. -/
def generateEval (module : String) (recs : List CheckedRecord) (e : Core) (t : Ty) : String :=
  lines <| #[s!"import Generated.{module}.Code", s!"open {module} in",
    "def main : IO UInt32 := Leafel.report (do"] ++ indent (indent (e.code recs "the expression" (test := true))) ++
    #[s!"  : {runTy t})", ""]

end Leafel
