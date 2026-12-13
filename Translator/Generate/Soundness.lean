import Translator.Generate.Functions

/-! The theorems about each routine, and the proofs in `Soundness.lean` that they make
it correct and make its laws hold. -/

namespace Leafel

open Text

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
whose type was declared `declared`. -/
private def functionValidity (gen : Gen) (known : Array Known) (declared : Ty) (a : Pure) : String :=
  let (ips, ir) := a.ty.uncurry
  let xs := argNames declared
  let hs := (premised gen declared).zipIdx.filterMap fun (p, i) => if p then some (i, s!"w'{i + 1}") else none
  let body := match a with
    | .var f ft =>
      match Known.validityOf known f with
      | some hf => applied hf ((premised gen ft).zipIdx.flatMap fun (pi : Bool × Nat) =>
          s!"x'{pi.2 + 1}" :: if pi.1 then [(hs.lookup pi.2).getD (trivialProof gen (ips.getD pi.2 .int))] else [])
      | none => trivialProof gen ir
    | .routine g gty =>
      let (gsig, types, valid) := gen.passed g gty hs
      let h := s!"(Leafel.Yields.value.returns ({applied s!"c'{g}" (types ++ xs ++ valid)}))"
      if gen.canBeInvalid gsig.result then s!"{h}.2{if gsig.ensures.isEmpty then "" else ".1"}" else trivialProof gen ir
    | _ => "(by assumption)"
  let binders := xs.zipIdx.flatMap fun (x, i) => x :: ((hs.lookup i).toList)
  s!"(fun {" ".intercalate binders} => {body})"

/-- Walk every path through a routine's body, collecting obligations and writing
the matching steps of the soundness proof. `done` proves that the value at the
end of a path is acceptable. With `computes`, the proof also keeps track of what each
variable is and which way the code went, to show what the routine computes; the
obligations are the same. -/
private partial def walk (gen : Gen) (r : CheckedRoutine) (known : Array Known) (c : Core)
    (done : Array Known → Pos → Pure → G (Array String)) (computes : Bool := false) : G (Array String) := do
  let walk (known : Array Known) (c : Core) (done : Array Known → Pos → Pure → G (Array String)) :=
    walk gen r known c done computes
  let real (p : Pure) := (p.real gen).prop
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
    let (steps, valid) ← match elem.validity gen.records (.var x elem), xs.ty.validity gen.records (.var rest xs.ty) with
      | some vx, some vr =>
        let hx ← freshValidity x vx
        let hr ← freshValidity rest vr
        let list := validProof gen known xs
        pure (#[s!"have {hx.name} : {real vx} := Leafel.valid_head (P := {validLambda gen elem}) {h'.name} {list}",
                s!"have {hr.name} : {real vr} := Leafel.valid_tail (P := {validLambda gen elem}) {h'.name} {list}"],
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
    let rd := gen.record rec_
    let σ := (rd.fields.map (·.1)).zip args
    let mut proofs := []
    for c in rd.invariant do
      proofs := proofs ++ [← oblige r s!"makes_{rec_}.{c.name}" .requires pos
        s!"`{r.sig.name}` makes a `{rec_}`, which requires `{c.text}`" pos s!"the new `{rec_}`" known
        ((c.prop.instTypes (rd.types.zip ts)).subst σ).prop]
    let ty := Ty.record rec_ ts
    let h ← freshFact (equation x (.make rec_ ts args))
    let fields := (rd.fields.zip args).filterMap fun ((_, t), a) =>
      if gen.canBeInvalid t then some (validProof gen known a) else none
    let (steps, valid) ← match ty.validity gen.records (.var x ty) with
      | some v =>
        let hv ← freshValidity x v
        let parts := fields ++ proofs
        let proof := if let [p] := parts then p else s!"⟨{", ".intercalate parts}⟩"
        pure (#[s!"have {hv.name} : {real v} := Leafel.valid_eq (P := {validLambda gen ty}) {h.name} {proof}"], #[hv])
      | none => pure (#[], #[])
    return #["returns_let", s!"intro {x} {h.name}"] ++ steps ++
      (← walk (known ++ #[.var x ty, h, .defines h.name] ++ valid) k done)
  | .call pos x (.routine sig) args k =>
    let declared := (gen.routine sig.name).sig
    let (callee, proofs) ← callProofs known pos sig declared args
    -- Whether the theorems know the routine as a function, and so what its result is.
    let subject := (← read).any (·.name == sig.name)
    let (pattern, learned) ← callResult x sig declared args subject
    after x (callTerm declared callee args proofs (subject || computes)) pattern (known ++ learned) k
  | .call _ x (.param f t result) args k =>
    let h ← freshFact (equation x (.app (.var f t) result args))
    let (steps, valid) ← match result.validity gen.records (.var x result), Known.validityOf known f with
      | some v, some hf =>
        let hv ← freshValidity x v
        let fact := applied hf ((args.zip (premised gen t)).flatMap fun (a, p) =>
          (a.real gen).term 1024 :: if p then [validProof gen known a] else [])
        pure (#[s!"have {hv.name} : {real v} := Leafel.valid_eq (P := {validLambda gen result}) {h.name} ({fact})"], #[hv])
      | _, _ => pure (#[], #[])
    let agree := applied s!"a'{f}" ((args.zip (agreeOn gen t)).flatMap fun (a, (_, _, v)) =>
      (a.real gen).term 1024 :: if v.isSome then [validProof gen known a] else [])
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
  /-- What a call to the routine `sig` (declared as `declared`) needs: the theorem about the
  routine to apply, and proofs that its arguments are valid, that they meet its `requires`,
  and, for a call to itself, that the measure gets smaller. -/
  callProofs (known : Array Known) (pos : Pos) (sig declared : Signature) (args : List Pure) :
      G (String × List String) := do
    let σ := (sig.params.map (·.1)).zip args
    let note := s!"the call to `{sig.name}`"
    let requires ← sig.requires.mapM fun p => oblige r s!"calls_{sig.name}.{p.name}" .requires pos
      s!"`{r.sig.name}` calls `{sig.name}`, which requires `{p.text}`" pos note known (p.prop.subst σ).prop
    -- The arguments are valid, as far as the routine's declared types say anything.
    let valid := (declared.params.zip args).filterMap fun ((_, t), a) =>
      if !gen.canBeInvalid t then none
      else if t matches .fn .. then some (functionValidity gen known t a)
      else some (validProof gen known a)
    if sig.name != r.sig.name then
      return (applied s!"c'{sig.name}" (sig.types.map (·.showArg (qualify := true))), valid ++ requires)
    let smaller ← oblige r "terminates" .terminates r.pos
      s!"`{sig.name}` terminates: some measure of its arguments gets smaller whenever it calls itself"
      pos note known (measured := true)
      s!"{applied "measure" (args.map (·.term 1024))} < {applied "measure" (paramNames r.sig)}"
    return ("ih'", s!"(Leafel.measure_step {smaller} k'lt)" :: valid ++ requires)
  /-- What a call that binds `x` to the result of `sig` tells: a pattern that takes apart what
  the theorem about the routine gives, and what is then known. `subject` says whether the
  theorems know the routine as a function. -/
  callResult (x : String) (sig declared : Signature) (args : List Pure)
      (subject : Bool) : G (String × Array Known) := do
    let σ := ("result", Pure.var x sig.result) :: (sig.params.map (·.1)).zip args
    let mut facts ← sig.ensures.mapM fun p => freshFact ((p.prop.subst σ).prop 26)
    let mut slots := facts.map (·.name)
    -- The result is valid, if the routine as declared says so.
    if gen.canBeInvalid declared.result then
      match sig.result.validity gen.records (.var x sig.result) with
      | some v =>
        let h ← freshValidity x v
        facts := h :: facts
        slots := h.name :: slots
      | none => slots := "_" :: slots
    -- A proof of what a routine computes knows what it computes itself, for each call.
    if computes && sig.name == r.sig.name then slots := "_" :: if slots.isEmpty then ["_"] else slots
    let mut pattern := if slots.isEmpty then "_" else tuple slots
    let mut defined := #[]
    if subject || computes then
      let h ← freshFact (equation x ((Callee.routine sig).value args))
      pattern := tuple (h.name :: if slots.isEmpty then ["_"] else slots)
      if subject then facts := h :: facts
      defined := #[Known.defines h.name]
    return (pattern, #[Known.var x sig.result] ++ facts ++ defined)
  /-- The proof that a call to `declared` returns, given what `callProofs` found. With `value`,
  it also says that the result is the routine's value as a function. -/
  callTerm (declared : Signature) (callee : String) (args : List Pure) (proofs : List String)
      (value : Bool) : String :=
    let shown := args.map fun a => (a.real gen).term 1024
    if declared.higherOrder then
      -- The routine is given functions that agree with pure ones, and computes the same as with those.
      let fns := (declared.params.zip args).filter (·.1.2 matches .fn ..)
      let given (pure_ : Bool) := s!"({applied callee (shown ++ proofs ++ fns.flatMap fun ((_, t), a) =>
        let (f, h) := functionArg gen t a pure_; [f, h])})"
      if r.sig.higherOrder then
        s!"(Leafel.ReturnsBoth.{if value then "transValue" else "trans"} {given false} {given true})"
      else s!"(Leafel.ReturnsBoth.{if value then "valueFst" else "fst"} {given false})"
    else
      let call := s!"({applied callee (shown ++ proofs)})"
      let call := if value then s!"(Leafel.Returns.value {call})" else call
      if r.sig.higherOrder then s!"(Leafel.ReturnsBoth.of {call})" else call
  /-- Carry on after a call that binds `x`. -/
  after (x callee pattern : String) (known : Array Known) (k : Core) (steps : Array String := #[]) : G (Array String) := do
    let lemmas := if r.sig.higherOrder then "Leafel.ReturnsBoth" else "Leafel.Returns"
    return #[s!"refine {lemmas}.{if k.returns x then "last" else "bind"} {callee} ?_", s!"intro {x} {pattern}"] ++ steps ++
      (← walk gen r known k done computes)
  /-- `x`, of type `t`, is valid because `h` says it is `p`. Nobody needs to see that. -/
  sameAs (known : Array Known) (x : String) (t : Ty) (h : String) (p : Pure) : G (Array String × Array Known) := do
    let some v := t.validity gen.records (.var x t) | return (#[], #[])
    let hv ← freshValidity x v false
    return (#[s!"have {hv.name} : {(v.real gen).prop} := Leafel.valid_eq (P := {validLambda gen t}) {h} {validProof gen known p}"], #[hv])

/-- That the result is valid, and satisfies `ensures`. -/
private def postcondition (gen : Gen) (sig : Signature) : String :=
  let valid := (sig.resultValidity gen (.var "result" sig.result)).toList
  conj ((valid ++ sig.ensures.map (·.prop)).map fun p => (p.real gen).prop 36)

/-- What a routine that takes functions is given in its code, and that it agrees with what
its theorems are about. -/
def Signature.given (gen : Gen) (sig : Signature) : List String :=
  sig.functionParams.map fun (f, t) => s!"∀ {f}' : {codeTy t}, ({agreement gen f t}) →"

/-- `∀ params, valid → requires → ... →` the routine returns a valid result satisfying `ensures`,
or `post` if there is one. -/
def CheckedRoutine.correct (gen : Gen) (r : CheckedRoutine)
    (post : Option String := none) : Array String :=
  let sig := r.sig
  (premises (sig.typeNames.map .type ++ sig.params.map (fun (x, t) => .var x t) ++
    (sig.paramValidity gen).map (fun (_, v) => .fact "" ((v.real gen).prop 26)) ++
    sig.requires.map fun p => .fact "" ((p.prop.real gen).prop 26)) ++ sig.given gen).toArray ++
  #[if let some post := post then sig.returns gen post
    else if sig.higherOrder then sig.returns gen (postcondition gen sig)
    else s!"∃ result, {sig.run gen} = pure result ∧ {postcondition gen sig}"]

/-! ## What a routine computes

A law sees the body of a routine as an equation, which has to be true of the code. Usually
it follows from the shape of the code alone. But a call that passes a routine that is
correct only for valid arguments, such as one that takes a record, computes what the body
says only where the call is allowed. Then the equation follows from a proof that walks the
code as the proof of correctness does, with the same theorems, and also shows that the result
is what the body says. -/

/-- The result is what the body says, and satisfies the contract. -/
def CheckedRoutine.computed (gen : Gen) (r : CheckedRoutine) : String :=
  s!"result = {((r.body.value []).real gen).term 51} ∧ {postcondition gen r.sig}"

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
def CheckedRoutine.prove (gen : Gen) (r : CheckedRoutine)
    (computes : Bool := false) : Array Obligation × Array String :=
  let sig := r.sig
  let post := if computes then r.computed gen else postcondition gen sig
  let ss := r.subjects gen
  let setup := ss.toArray.flatMap (·.establish gen) ++
    if sig.types.isEmpty then #[] else #[applied "intro" (typeIntros sig.typeNames)]
  let self := s!"{gen.module}.{sig.name}"
  let go : G (Array String) := do
    let valid ← (sig.paramValidity gen).mapM fun (x, v) => freshValidity x v
    let pres ← sig.requires.mapM fun p => freshFact (p.prop.prop 26)
    let known := sig.typeNames.map Known.type ++ (sig.params.map fun (x, t) => Known.var x t) ++ valid ++ pres
    let body ← walk gen r known.toArray r.body (computes := computes) fun known pos p => do
      let proofs ← sig.ensures.mapM fun q =>
        oblige r q.name .ensures q.pos s!"`{sig.name}` ensures `{q.text}`" pos "this result" known
          (q.prop.subst [("result", p)]).prop
      let valid := if gen.canBeInvalid sig.result then [validProof gen known p] else []
      if computes then
        return #[s!"exact ⟨{computedProof known}, {tuple (valid ++ proofs)}⟩"]
      return #[s!"exact {tuple (valid ++ proofs)}"]
    sig.requires.forM (obligeCalls r known.toArray)
    let resultValid := ((sig.resultValidity gen (.var "result" sig.result)).map fun v =>
      Known.validity "result" "_" v).toList
    let after := known ++ [.var "result" sig.result] ++ resultValid ++ sig.ensures.map fun q => .fact "" (q.prop.prop 26)
    sig.ensures.forM (obligeCalls r after.toArray)
    let xs := sig.params.map (·.1)
    let vs := valid.map (·.name)
    let shown := (valid.filter (·.shown)).map (·.name)
    let hs := pres.map (·.name) ++ sig.functionParams.flatMap fun (f, _) => [s!"{f}'", s!"a'{f}"]
    let functions := ss.flatMap (·.args gen) ++ sig.typeNames
    -- Split each theorem into its paths. The measure has been chosen already.
    let split := (← get).1.map fun o =>
      let parts := (List.range o.paths.size).map fun i => o.pathHyp (i + 1)
      s!"have {tuple parts} := {applied o.hyp ((if o.kind == .terminates then [] else functions) ++ xs ++ shown ++ pres.map (·.name))}"
    let steps := split ++ #[s!"unfold {self}"] ++ body
    if !r.recursive then
      return setup ++ (if (xs ++ vs ++ hs).isEmpty then #[] else #[applied "intro" (xs ++ vs ++ hs)]) ++
          #[s!"show {sig.returns gen post}"] ++ steps
    -- Induction on the measure.
    let size := applied "measure'" xs
    let conditions := (sig.paramValidity gen).map (fun (_, v) => s!"{(v.real gen).prop 26} →") ++
      sig.requires.map (fun p => s!"{(p.prop.real gen).prop 26} →") ++ sig.given gen
    return setup ++ #[s!"obtain ⟨measure', o'terminates⟩ := {applied "o'terminates" functions}",
        s!"suffices main' : ∀ k' : Nat, {" ".intercalate (sig.params.map fun (x, t) => s!"∀ {x} : {t.lean},")} {size} < k' →",
        s!"    {" ".intercalate conditions} {sig.returns gen post} from",
        s!"  {if xs.isEmpty then "" else s!"fun {" ".intercalate xs} => "}{applied "main' _" xs} (Nat.lt_succ_self _)",
        "intro k'",
        "induction k' with",
        s!"| zero => {applied "intro" (xs ++ ["k'lt"])}; exact (Nat.not_lt_zero _ k'lt).elim",
        "| succ k' ih' =>",
        s!"  {applied "intro" (xs ++ ["k'lt"] ++ vs ++ hs)}"] ++ indent steps
  let (proof, os, _) := (go.run (ss.flatMap (·.known gen))).run (#[], 0)
  let hyps := os.map (fun o => s!"({o.hyp} : {gen.module}.{o.name})") ++
    ((hypotheses r.callees ss).map fun (h, p) => s!"({h} : {gen.module}.{p})").toArray
  let (name, goal) := if computes then ("computes", "Computes") else ("sound", "Correct")
  (os, #[s!"theorem {sig.name}.{name}"] ++ indent (indent hyps) ++ #[s!"    : {self}.{goal} := by"] ++
    indent proof)

/-! ## Laws -/

/-- The theorem for a law. -/
def CheckedRoutine.lawObligation (gen : Gen) (r : CheckedRoutine) (law : Spec) : Obligation :=
  { owner := r.sig.name, name := s!"{r.sig.name}.{law.name}", kind := .satisfies, pos := law.pos,
    description := s!"`{r.sig.name}` satisfies `{law.text}`"
    common := premises ((r.lawSubjects gen [law]).flatMap (·.known gen)), paths := (law.paths.map (·.1)).toArray }

/-- The laws, about what the code computes. -/
def CheckedRoutine.lawful (gen : Gen) (r : CheckedRoutine) : Array String :=
  #[conj <| r.laws.map fun law => match law.paths with
    | [(_, p)] => (p.real gen).prop 36
    | ps => s!"({conj (ps.map fun (_, p) => s!"({(p.real gen).prop})")})"]

/-- The proof that the theorems for a routine's laws make them true of the code. -/
def CheckedRoutine.proveLawful (gen : Gen) (r : CheckedRoutine) : Array String :=
  let ss := r.lawSubjects gen r.laws
  let laws := r.laws.map fun law =>
    applied (r.lawObligation gen law).hyp <| (r.lawSubjects gen [law]).flatMap fun s =>
      s.args gen
  let hyps := r.laws.map (fun law => s!"({(r.lawObligation gen law).hyp} : {gen.module}.{r.sig.name}.{law.name})") ++
    (hypotheses [] ss).map fun (h, p) => s!"({h} : {gen.module}.{p})"
  #[s!"theorem {r.sig.name}.lawful"] ++ indent (indent hyps.toArray) ++
    #[s!"    : {gen.module}.{r.sig.name}.Lawful := by"] ++
    indent ((ss.toArray.flatMap (·.establish gen)).push s!"exact {tuple laws}")

end Leafel
