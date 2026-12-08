import Translator.Check

/-! Generating Lean. Each source module `Demo` becomes three files:

* `Generated/Demo/Code.lean`: the program. It contains no proofs.
* `Generated/Demo/Theorems.lean`: the statements to be proved, and nothing else.
* `Generated/Demo/Soundness.lean`: proofs that the small theorems about each
  routine add up to the correctness of its code. Lean checks these, so a mistake
  in how this file chooses the theorems can't make a wrong program look verified.

The output depends only on the source text and never on line numbers, so that
moving code around doesn't change it. -/

namespace Leafel

/-! ## Printing expressions -/

private def Op.lean : Op → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%" | .append => "++"
  | .cons => "::" | .eq => "=" | .ne => "≠" | .lt => "<" | .le => "≤" | .gt => ">" | .ge => "≥"
  | .mem => "∈" | .and => "∧" | .or => "∨" | .imp => "→"

/-- Lean's precedences: of the operator, and required of each operand. -/
private def Op.prec : Op → Nat × Nat × Nat
  | .imp => (25, 26, 25) | .or => (30, 31, 30) | .and => (35, 36, 35)
  | .eq | .ne | .lt | .le | .gt | .ge | .mem => (50, 51, 51)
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

mutual

/-- Print as a Lean value. A `Bool` comes out as a `Bool`. -/
partial def Pure.term (prec : Nat := 0) (e : Pure) : String :=
  match e with
  | .var x _ => x
  | .int n => toString n
  | .bool b => toString b
  | .string s => s.quote
  | .list t es => s!"([{", ".intercalate (es.map fun e => e.term)}] : List {paren (t matches .list _) t.lean})"
  | .neg a => paren (prec > 75) s!"-{a.term 76}"
  | .value a => a.term prec
  | .length a => s!"({a.term 1024}.length : Int)"
  | .ite c a b => s!"(if {c.prop} then {a.term} else {b.term} : {a.ty.lean})"
  | .bin .cons a b => paren (prec > 67) s!"{a.typed 68} :: {b.term 67}"
  | .bin op a b =>
    if e.ty == .bool then s!"decide ({e.prop})" |> paren (prec > 1023) else
    let (p, l, r) := op.prec
    paren (prec > p) s!"{a.term l} {op.lean} {b.term r}"
  | .not _ | .quant .. => paren (prec > 1023) s!"decide ({e.prop})"

/-- Print a value where Lean can't tell its type from the context. -/
partial def Pure.typed (prec : Nat) (e : Pure) : String :=
  if e.anchored then e.term prec else s!"({e.term} : Int)"

/-- Print a `Bool` expression as a Lean proposition. -/
partial def Pure.prop (prec : Nat := 0) (e : Pure) : String :=
  match e with
  | .bool b => if b then "True" else "False"
  | .not a => paren (prec > 1023) s!"¬{a.prop 1024}"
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

/-- Can this contract be tested at run time? -/
private partial def Pure.testable : Pure → Bool
  | .var .. | .int _ | .bool _ | .string _ => true
  | .list _ es => es.all testable
  | .bin _ a b => a.testable && b.testable
  | .not a | .neg a | .length a | .value a => a.testable
  | .ite c a b => c.testable && a.testable && b.testable
  | .quant _ _ (.inl _) _ => false
  | .quant _ _ (.inr xs) body => xs.testable && body.testable

private def binders (xs : List (String × Ty)) : String :=
  " ".intercalate (xs.map fun (x, t) => s!"({x} : {t.lean})")

private def indent (lines : Array String) : Array String := lines.map ("  " ++ ·)

private def bullet (lines : Array String) : Array String :=
  lines.mapIdx fun i l => (if i == 0 then "· " else "  ") ++ l

private def applied (f : String) (args : List String) : String := " ".intercalate (f :: args)

/-! ## Code -/

private def Callee.code : Callee → String
  | .routine sig => sig.name
  | .div => "Leafel.div"
  | .mod => "Leafel.mod"

/-- Does this do nothing but return `x`? Then the step before it is a tail call. -/
private def Core.returns (x : String) : Core → Bool
  | .ret _ (.var y _) => x == y
  | _ => false

private def checkLine (who kind : String) (s : Spec) : String :=
  if s.prop.testable then s!"Leafel.check ({s.prop.prop}) {(s!"{who} {kind} {s.text}").quote}"
  else s!"-- Can't be tested at run time: {kind} {s.text}"

private partial def Core.code (who : String) : Core → Array String
  | .ret _ p => #[s!"pure {p.term 1024}"]
  | .call _ x f args k =>
    let call := applied f.code (args.map (·.term 1024))
    if k.returns x then #[call] else #[s!"let {x} ← {call}"] ++ k.code who
  | .letIn x p k => #[s!"let {x} : {p.ty.lean} := {p.term}"] ++ k.code who
  | .assert p k => #[checkLine who "asserts" p] ++ k.code who
  | .ite c a b =>
    #[s!"if {c.prop} then do"] ++ indent (a.code who) ++ #["else do"] ++ indent (b.code who)
  | .cases xs a h t b =>
    #[s!"match {xs.term} with", "| [] => do"] ++ indent (a.code who) ++
    #[s!"| {h} :: {t} => do"] ++ indent (b.code who)
  | .join x t m k =>
    #[s!"let {x} ← (do"] ++ indent (indent (m.code who)) ++ #[s!"  : Leafel.Run {paren (t matches .list _) t.lean})"] ++
    k.code who

private def runTy (t : Ty) : String := s!"Leafel.Run {paren (t matches .list _) t.lean}"

private def CheckedRoutine.code (r : CheckedRoutine) : Array String :=
  let sig := r.sig
  let pre := sig.requires.map (checkLine sig.name "requires") |>.toArray
  let body := r.body.code sig.name
  let body :=
    if sig.ensures.any (·.prop.testable) then
      #["let result ← (do"] ++ indent (indent body) ++ #[s!"  : {runTy sig.result})"] ++
      (sig.ensures.map (checkLine sig.name "ensures")).toArray ++ #["pure result"]
    else (sig.ensures.map (checkLine sig.name "ensures")).toArray ++ body
  #[s!"def {applied sig.name [binders sig.params]} : {runTy sig.result} := do"] ++
  indent (pre ++ body) ++ (if r.recursive then #["partial_fixpoint"] else #[])

/-! ## Theorems -/

inductive Kind where
  | requires | ensures | decreases | assert
  deriving BEq

def Kind.show : Kind → String
  | .requires => "requires" | .ensures => "ensures" | .decreases => "decreases" | .assert => "assert"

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
  | var (x : String) (t : Ty)
  | fact (name : String) (prop : String)

private abbrev G := StateM (Array Obligation × Nat)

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
  | .var x _ | .fact x _ => x

/-- What is known, as the premises of a theorem. -/
private def premises (known : List Known) : List String :=
  let rec go (names : List String) : List Known → List String
    | .var x t :: .var y t' :: rest =>
      if t == t' then go (names ++ [x]) (.var y t' :: rest) else binder (names ++ [x]) t :: go [] (.var y t' :: rest)
    | .var x t :: rest => binder (names ++ [x]) t :: go [] rest
    | .fact _ p :: rest => s!"{p} →" :: go [] rest
    | [] => []
  go [] known
where binder (xs : List String) (t : Ty) : String := s!"∀ {" ".intercalate xs} : {t.lean},"

/-- What the soundness proof calls a theorem, and one path of it. -/
private def Obligation.hyp (o : Obligation) : String :=
  "o'" ++ (o.name.drop (o.routine.length + 1)).toString.replace "." "'"
private def Obligation.pathHyp (o : Obligation) (i : Nat) : String := s!"{o.hyp}'{i}"

/-- Record that something must hold at this point. Returns the term that proves it here. -/
private def oblige (r : CheckedRoutine) (name : String) (kind : Kind) (clausePos : Pos)
    (description : String) (pos : Pos) (note : String) (known : Array Known) (goal : String) :
    G String := do
  let (os, n) ← get
  let name := s!"{r.sig.name}.{name}"
  let (common, here) := known.toList.splitAt (r.sig.params.length + r.sig.requires.length)
  let i := (os.findIdx? (·.name == name)).getD os.size
  let o := os[i]?.getD { routine := r.sig.name, name, kind, pos := clausePos, description,
                         common := premises common, paths := #[] }
  let o := { o with paths := o.paths.push { pos, note, premises := premises here, goal } }
  set (if i < os.size then os.set! i o else os.push o, n)
  return s!"({applied (o.pathHyp o.paths.size) (here.map (·.name))})"

private def conj (ps : List String) : String :=
  if ps.isEmpty then "True" else " ∧ ".intercalate ps

/-- A proof of `conj`, or a pattern that takes one apart. -/
private def tuple : List String → String
  | [] => "⟨⟩"
  | [p] => p
  | ps => s!"⟨{", ".intercalate ps}⟩"

/-- Walk every path through a routine's body, collecting obligations and writing
the matching steps of the soundness proof. `done` proves that the value at the
end of a path is acceptable. -/
private partial def walk (r : CheckedRoutine) (known : Array Known) (c : Core)
    (done : Array Known → Pos → Pure → G (Array String)) : G (Array String) := do
  match c with
  | .ret pos p => return #["refine Leafel.Returns.ret ?_"] ++ (← done known pos p)
  | .letIn x p k =>
    let h ← freshFact (equation x p)
    return #["returns_let", s!"intro {x} {h.name}"] ++
      (← walk r (known ++ #[.var x p.ty, h]) k done)
  | .assert p k =>
    let proof ← oblige r p.name .assert p.pos s!"`{r.sig.name}` asserts `{p.text}`" p.pos
      "the assertion" known p.prop.prop
    let h ← freshFact (p.prop.prop 26)
    let step := if p.prop.testable then #[s!"refine Leafel.Returns.check {h.name} ?_"] else #[]
    return #[s!"have {h.name} := {proof}"] ++ step ++ (← walk r (known.push h) k done)
  | .ite c a b =>
    let h ← freshFact (c.prop 26)
    let h' ← freshFact ((Pure.not c).prop 26)
    return #["refine Leafel.Returns.ite ?_ ?_"] ++
      bullet (#[s!"intro {h.name}"] ++ (← walk r (known.push h) a done)) ++
      bullet (#[s!"intro {h'.name}"] ++ (← walk r (known.push h') b done))
  | .cases xs a x rest b =>
    let elem := match xs.ty with | .list t => t | t => t
    let h ← freshFact (Pure.bin .eq xs (.list elem [])).prop
    let h' ← freshFact (Pure.bin .eq xs (.bin .cons (.var x elem) (.var rest xs.ty))).prop
    return #["returns_match"] ++
      bullet (#[s!"intro {h.name}"] ++ (← walk r (known.push h) a done)) ++
      bullet (#[s!"intro {x} {rest} {h'.name}"] ++
        (← walk r (known ++ #[.var x elem, .var rest xs.ty, h']) b done))
  | .join x t m k =>
    return #["refine Leafel.Returns.join ?_"] ++ (← walk r known m fun known _ p => do
      let h ← freshFact (equation x p)
      return #[s!"intro {x} {h.name}"] ++
        (← walk r (known ++ #[.var x t, h]) k done))
  | .call pos x (.routine sig) args k =>
    let σ := (sig.params.map (·.1)).zip args
    let note := s!"the call to `{sig.name}`"
    let mut proofs := []
    for p in sig.requires do
      proofs := proofs ++ [← oblige r s!"calls_{sig.name}.{p.name}" .requires pos
        s!"`{r.sig.name}` calls `{sig.name}`, which requires `{p.text}`" pos note known (p.prop.subst σ).prop]
    let args := args.map (·.term 1024)
    let mut callee := s!"c'{sig.name}"
    if sig.name == r.sig.name then
      let m := r.sig.decreases.get!
      let smaller ← oblige r "decreases" .decreases r.decreasesPos
        s!"`{sig.name}` calls itself, so `decreases` must be nonnegative, and smaller for the call"
        pos note known s!"{(Pure.bin .le (.int 0) m).prop 36} ∧ {(Pure.bin .lt (m.subst σ) m).prop 35}"
      callee := "ih'"
      proofs := s!"(Leafel.variant_step {smaller} k'lt)" :: proofs
    let σ := ("result", Pure.var x sig.result) :: σ
    let facts ← sig.ensures.mapM fun p => freshFact ((p.prop.subst σ).prop 26)
    let pattern := if facts.isEmpty then "_" else tuple (facts.map (·.name))
    after x s!"({applied callee (args ++ proofs)})" pattern (known ++ #[.var x sig.result] ++ facts) k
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
    if let .ret pos p := k then
      if k.returns x then
        return #[s!"refine Leafel.Returns.imp {callee} ?_", s!"intro {x} {pattern}"] ++ (← done known pos p)
    return #[s!"refine Leafel.Returns.bind {callee} ?_", s!"intro {x} {pattern}"] ++ (← walk r known k done)

private def postcondition (sig : Signature) : String := conj (sig.ensures.map (·.prop.prop 36))

/-- `∀ params, requires → ... →` the routine returns a result satisfying `ensures`. -/
private def CheckedRoutine.correct (module : String) (r : CheckedRoutine) : Array String :=
  let sig := r.sig
  (premises (sig.params.map (fun (x, t) => .var x t) ++
    sig.requires.map fun p => .fact "" (p.prop.prop 26))).toArray ++
  #[s!"∃ result, {applied s!"{module}.{sig.name}" (sig.params.map (·.1))} = pure result ∧ {postcondition sig}"]

structure Output where
  code : String
  theorems : String
  soundness : String
  obligations : Array Obligation

private partial def Core.callees : Core → List String
  | .ret .. => []
  | .call _ _ (.routine sig) _ k => sig.name :: k.callees
  | .call _ _ _ _ k | .letIn _ _ k | .assert _ k => k.callees
  | .ite _ a b | .cases _ a _ _ b | .join _ _ a b => a.callees ++ b.callees

/-- The other routines that `r` calls. -/
def CheckedRoutine.callees (r : CheckedRoutine) : List String :=
  r.body.callees.eraseDups.filter (· != r.sig.name)

/-- The theorems about a routine, and the proof that they make it correct. Routines
get their full names here, since a clause may be named after one. -/
private def CheckedRoutine.prove (module : String) (r : CheckedRoutine) : Array Obligation × Array String :=
  let sig := r.sig
  let self := s!"{module}.{sig.name}"
  let go : G (Array String) := do
    let pres ← sig.requires.mapM fun p => freshFact (p.prop.prop 26)
    let known := (sig.params.map fun (x, t) => Known.var x t) ++ pres
    let body ← walk r known.toArray r.body fun known pos p => do
      let proofs ← sig.ensures.mapM fun q =>
        oblige r q.name .ensures q.pos s!"`{sig.name}` ensures `{q.text}`" pos "this result" known
          (q.prop.subst [("result", p)]).prop
      return #[s!"exact {tuple proofs}"]
    let checkPres := (sig.requires.zip pres).filter (·.1.prop.testable) |>.map fun (_, h) =>
      s!"refine Leafel.Returns.check {h.name} ?_"
    let qs := sig.ensures.zipIdx 1 |>.map fun (q, j) => (q, s!"q'{j}")
    let body :=
      if sig.ensures.any (·.prop.testable) then
        #[s!"refine Leafel.Returns.bind (P := fun result => {postcondition sig}) ?_ ?_"] ++ bullet body ++
        bullet (#[s!"intro result {tuple (qs.map (·.2))}"] ++
          ((qs.filter (·.1.prop.testable)).map fun (_, q) => s!"refine Leafel.Returns.check {q} ?_").toArray ++
          #[s!"exact Leafel.Returns.ret {tuple (qs.map (·.2))}"])
      else body
    let xs := sig.params.map (·.1)
    let hs := pres.map (·.name)
    -- Split each theorem into its paths.
    let split := (← get).1.map fun o =>
      let parts := (List.range o.paths.size).map fun i => o.pathHyp (i + 1)
      s!"have {tuple parts} := {applied o.hyp (xs ++ hs)}"
    let steps := split ++ #[s!"unfold {self}"] ++ checkPres.toArray ++ body
    let some m := if r.recursive then sig.decreases else none
      | return (if (xs ++ hs).isEmpty then #[] else #[applied "intro" (xs ++ hs)]) ++ steps
    let size := s!"({(Pure.bin .add m (.int 1)).typed 0}).toNat"
    return #[s!"suffices main' : ∀ k' : Nat, {" ".intercalate (sig.params.map fun (x, t) => s!"∀ {x} : {t.lean},")} {size} < k' →",
        s!"    {" ".intercalate (sig.requires.map fun p => s!"{p.prop.prop 26} →")} Leafel.Returns ({applied self xs}) fun result => {postcondition sig} from",
        s!"  {if xs.isEmpty then "" else s!"fun {" ".intercalate xs} => "}{applied "main' _" xs} (Nat.lt_succ_self _)",
        "intro k'",
        "induction k' with",
        s!"| zero => {applied "intro" (xs ++ ["k'lt"])}; exact (Nat.not_lt_zero _ k'lt).elim",
        "| succ k' ih' =>",
        s!"  {applied "intro" (xs ++ ["k'lt"] ++ hs)}"] ++ indent steps
  let (proof, os, _) := go.run (#[], 0)
  let hyps := os.map (fun o => s!"({o.hyp} : {module}.{o.name})") ++
    (r.callees.map fun f => s!"(c'{f} : {module}.{f}.Correct)").toArray
  (os, #[s!"theorem {sig.name}.sound"] ++ indent (indent hyps) ++ #[s!"    : {self}.Correct := by"] ++
    indent proof)

private def lines (ls : Array String) : String := "\n".intercalate ls.toList

private def statement (doc name : String) (body : Array String) : String :=
  -- Source text quoted in the comment must not be able to end it.
  lines <| #[s!"/-- {doc.replace "-/" "- /"} -/", s!"def {name} : Prop :="] ++ indent body

def generate (module : String) (rs : List CheckedRoutine) : Output := Id.run do
  let file (what : String) (imports : List String) (body : List String) : String :=
    "\n\n".intercalate <|
      [s!"-- {what}\n-- Generated by `leafel gen` from src/{module}.leafel. Do not edit.",
       "\n".intercalate (imports.map ("import " ++ ·)), s!"namespace {module}",
       "set_option linter.unusedVariables false"] ++ body ++ [s!"end {module}\n"]
  let proved := rs.map fun r => (r, r.prove module)
  return {
    code := file "The program." ["Leafel.Runtime"] (rs.map fun r => lines r.code)
    theorems := file "What has to be proved. `Correct` is the goal for each routine; the rest are steps toward it."
      [s!"Generated.{module}.Code"] <| proved.flatMap fun (r, os, _) =>
        statement s!"`{r.sig.name}` returns a result, and the result satisfies its contract."
          s!"{r.sig.name}.Correct" (r.correct module) ::
        (os.map fun o => statement o.description o.name o.statement).toList
    soundness := file "Proofs that the theorems about each routine make its code correct."
      [s!"Generated.{module}.Theorems", "Leafel.Soundness"] (proved.map fun (_, _, p) => lines p)
    obligations := (proved.map fun (_, os, _) => os).toArray.flatten }

/-- A program that evaluates one expression. -/
def generateEval (module : String) (e : Core) (t : Ty) : String :=
  lines <| #[s!"import Generated.{module}.Code", s!"open {module} in",
    "def main : IO UInt32 := Leafel.report (do"] ++ indent (indent (e.code "expression")) ++
    #[s!"  : {runTy t})", ""]

end Leafel
