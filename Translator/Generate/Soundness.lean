import Translator.Generate.Functions

/-! The theorems about each routine, and the proofs in `Soundness.lean` that they make
it correct and make its laws hold. -/

namespace Leafel

open Text

/-- The type of a measure of a routine's arguments. -/
private def measureTy (sig : Signature) : String :=
  " → ".intercalate (sig.params.map (fun (_, t) => t.lean) ++ ["Nat"])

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
      (d.description s!"`{r.sig.name}`") d.pos s!"the call to `{d.routine}`" known d.prop.prop

/-- That the parts of `xs` are valid, where `h` says that it has the form `ctor`: the steps
that show it, and the facts. -/
private def partsValid (gen : Gen) (known : Array Known) (xs : Pure) (ctor : String)
    (parts : List (String × Ty)) (h : Known) : G (Array String × Array Known) := do
  -- A form of a variant type: the parts of its validity, each a fact of its own.
  if let .record r args := xs.ty then
    let rd := gen.record r
    let some form := rd.ctors.find? (·.name == ctor) | return (#[], #[])
    if !gen.canBeInvalid xs.ty then return (#[], #[])
    let ps := form.validParts gen.records (rd.types.zip args) parts
    let lemma := applied s!"{r}.valid'{ctor}" (parts.map (·.1))
    let whole := s!"(Eq.mp ({lemma}) (Leafel.valid_of_eq (P := {validLambda gen xs.ty}) {h.name} {validProof gen known xs}))"
    let mut steps := #[]
    let mut facts := #[]
    for ((p, field), i) in ps.zipIdx do
      if field.any (·.2) then continue
      let k ← match field with
        | some (j, _) => freshValidity (parts[j]!.1) p
        | none => freshFact ((p.real gen).prop 26)
      steps := steps.push s!"have {k.name} : {(p.real gen).prop} := {part whole i ps.length}"
      facts := facts.push k
    return (steps, facts)
  let .list elem := xs.ty | return (#[], #[])
  let ("cons", [(x, tx), (rest, tr)]) := (ctor, parts) | return (#[], #[])
  let (some vx, some vr) := (tx.validity gen.records (.var x tx), tr.validity gen.records (.var rest tr))
    | return (#[], #[])
  let hx ← freshValidity x vx
  let hr ← freshValidity rest vr
  let list := validProof gen known xs
  return (#[s!"have {hx.name} : {(vx.real gen).prop} := Leafel.valid_head (P := {validLambda gen elem}) {h.name} {list}",
            s!"have {hr.name} : {(vr.real gen).prop} := Leafel.valid_tail (P := {validLambda gen elem}) {h.name} {list}"],
          #[hx, hr])

/-- Walk every path through a routine's body, collecting obligations and writing
the matching steps of the soundness proof. `done` proves that the value at the
end of a path is acceptable. -/
private partial def walk (gen : Gen) (r : CheckedRoutine) (known : Array Known) (c : Core)
    (done : Array Known → Pos → Pure → G (Array String)) : G (Array String) := do
  let walk (known : Array Known) (c : Core) (done : Array Known → Pos → Pure → G (Array String)) :=
    walk gen r known c done
  let real (p : Pure) := (p.real gen).prop
  match c with
  | .ret pos p => return #[s!"refine Leafel.Returns.ret ?_"] ++ (← done known pos p)
  | .letIn x p k =>
    let h ← freshFact (equation x p)
    let (steps, v) ← sameAs known x p.ty h.name p
    return #["returns_let", s!"intro {x} {h.name}"] ++ steps ++
      (← walk (known ++ #[.var x p.ty, h] ++ v) k done)
  | .assert p k =>
    obligeCalls r known p
    let proof ← oblige r p.name .assert p.pos s!"`{r.sig.name}` asserts `{p.text}`" p.pos
      "the assertion" known p.prop.prop
    let h ← freshFact (p.prop.prop 26)
    return #[s!"have {h.name} := {proof}"] ++ (← walk (known.push h) k done)
  | .ite c a b =>
    let h ← freshFact (c.prop 26)
    let h' ← freshFact ((Pure.not c).prop 26)
    return #[s!"refine Leafel.Returns.ite ?_ ?_"] ++
      bullet (#[s!"intro {h.name}"] ++ (← walk (known.push h) a done)) ++
      bullet (#[s!"intro {h'.name}"] ++ (← walk (known.push h') b done))
  | .cases xs arms =>
    -- Each case knows the form of `xs`, and what its parts are.
    let arms ← arms.mapM fun a => do
      let parts := a.vars
      let h ← freshFact (Pure.bin .eq xs (xs.ty.ctorValue a.ctor (parts.map fun (x, t) => .var x t))).prop
      return (a, parts, h)
    -- The parts of a valid value are valid.
    let arms ← arms.mapM fun (a, parts, h) => do
      let (steps, valid) ← partsValid gen known xs a.ctor parts h
      return (a, parts, h, steps, valid)
    return #["returns_match"] ++ (← arms.toArray.flatMapM fun (a, parts, h, steps, valid) => do
      let intro := s!"intro {" ".intercalate (a.vars.map (·.1) ++ [h.name])}"
      let vars := parts.toArray.map fun (x, t) => Known.var x t
      return bullet (#[intro] ++ steps ++ (← walk (known ++ vars ++ #[h] ++ valid) a.body done)))
  | .omitted pos t ctor _ =>
    let proof ← oblige r s!"omits.{ctor}" .requires pos
      s!"`{r.sig.name}` omits the case `{omittedCase gen t ctor}`, so it must be impossible" pos "the `match`" known "False"
    return #[s!"exact {proof}.elim"]
  | .join x t m k =>
    return #[s!"refine Leafel.Returns.{if k.returns x then "last" else "bind"}Join ?_"] ++ (← walk known m fun known _ p => do
      let h ← freshFact (equation x p)
      let (steps, v) ← sameAs known x t h.name p
      return #[s!"intro {x} {h.name}"] ++ steps ++
        (← walk (known ++ #[.var x t, h] ++ v) k done))
  | .make pos x rec_ ctor ts args k =>
    let rd := gen.record rec_
    let form := (rd.forms.find? fun f => ctor.all (· == f.name)).getD default
    let made := ctor.getD rec_
    let σ := (form.fields.map (·.1)).zip args
    let mut proofs := []
    for c in form.invariant do
      proofs := proofs ++ [← oblige r s!"makes_{made}.{c.name}" .requires pos
        s!"`{r.sig.name}` makes a `{made}`, which requires `{c.text}`" pos s!"the new `{made}`" known
        ((c.prop.instTypes (rd.types.zip ts)).subst σ).prop]
    let ty := Ty.record rec_ ts
    let h ← freshFact (equation x (.make rec_ ctor ts args))
    let fields := (form.fields.zip args).filterMap fun ((_, t), a) =>
      if gen.canBeInvalid t then some (validProof gen known a) else none
    let (steps, valid) ← match ty.validity gen.records (.var x ty) with
      | some v =>
        let hv ← freshValidity x v
        let parts := fields ++ proofs
        let proof := if let [p] := parts then p else s!"⟨{", ".intercalate parts}⟩"
        -- What a form of a variant type needs, which its lemma says.
        let proof := match ctor with
          | some c => s!"(Eq.mpr ({applied s!"{rec_}.valid'{c}" (args.map fun (a : Pure) => (a.real gen).term 1024)}) {proof})"
          | none => proof
        pure (#[s!"have {hv.name} : {real v} := Leafel.valid_eq (P := {validLambda gen ty}) {h.name} {proof}"], #[hv])
      | none => pure (#[], #[])
    return #["returns_let", s!"intro {x} {h.name}"] ++ steps ++
      (← walk (known ++ #[.var x ty, h] ++ valid) k done)
  | .call pos x (.routine sig) args k =>
    let declared := (gen.routine sig.name).sig
    let (callee, proofs) ← callProofs known pos sig declared args
    -- Whether the theorems know the routine as a function, and so what its result is.
    let subject := (← read).any (·.name == sig.name)
    let (pattern, learned) ← callResult x sig declared args subject
    after x (callTerm callee args proofs subject) pattern (known ++ learned) k
  | .call pos x (.param f t result) args k =>
    -- A function, where it is defined, returns a valid result.
    let duty : Duty := { pos, routine := f, clause := "allows", text := "", prop := .allows (.var f t) args }
    let allowed ← oblige r s!"calls_{f}.allows" .requires pos (duty.description s!"`{r.sig.name}`") pos
      s!"the call to `{f}`" known duty.prop.prop
    let h ← freshFact (equation x (.app (.var f t) result args))
    let (slot, valid) ← match result.validity gen.records (.var x result) with
      | some v => do let hv ← freshValidity x v; pure (hv.name, #[hv])
      | none => pure ("_", #[])
    let named := args.zipIdx.map fun (a, i) => s!"(x{i + 1} := {(a.real gen).term})"
    let call := s!"({applied s!"Leafel.Fn{args.length}.returns" (named ++ [allowed])})"
    after x call (tuple [h.name, slot]) (known ++ #[.var x result, h] ++ valid) k
  | .call pos x f args k =>
    let (name, op) := if f matches .div then ("div", Op.div) else ("mod", Op.mod)
    let [a, b] := args | return #[]
    let proof ← oblige r s!"calls_{name}.nonzero" .requires pos
      s!"`{r.sig.name}` uses `{op.lean}`, which requires a nonzero divisor" pos
      s!"the division by `{b.term}`" known (Pure.bin .ne b (.int 0)).prop
    let h ← freshFact (equation x (.bin op a b))
    let call := s!"(Leafel.{name}_returns {proof})"
    after x call h.name (known ++ #[.var x .int, h]) k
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
      if gen.canBeInvalid t then some (validProof gen known a) else none
    if sig.name != r.sig.name then
      return (applied s!"c'{sig.name}" (sig.types.map (·.leanArg)), valid ++ requires)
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
    let mut pattern := if slots.isEmpty then "_" else tuple slots
    if subject then
      let h ← freshFact (equation x ((Callee.routine sig).value args))
      pattern := tuple (h.name :: if slots.isEmpty then ["_"] else slots)
      facts := h :: facts
    return (pattern, #[Known.var x sig.result] ++ facts)
  /-- The proof that a call returns, given what `callProofs` found. With `value`, it also says
  that the result is the routine's value as a function. -/
  callTerm (callee : String) (args : List Pure) (proofs : List String) (value : Bool) : String :=
    let shown := args.map fun a => (a.real gen).term 1024
    let call := s!"({applied callee (shown ++ proofs)})"
    if value then s!"(Leafel.Returns.value {call})" else call
  /-- Carry on after a call that binds `x`. -/
  after (x callee pattern : String) (known : Array Known) (k : Core) (steps : Array String := #[]) : G (Array String) := do
    return #[s!"refine Leafel.Returns.{if k.returns x then "last" else "bind"} {callee} ?_", s!"intro {x} {pattern}"] ++ steps ++
      (← walk gen r known k done)
  /-- `x`, of type `t`, is valid because `h` says it is `p`. Nobody needs to see that. -/
  sameAs (known : Array Known) (x : String) (t : Ty) (h : String) (p : Pure) : G (Array String × Array Known) := do
    let some v := t.validity gen.records (.var x t) | return (#[], #[])
    let hv ← freshValidity x v false
    return (#[s!"have {hv.name} : {(v.real gen).prop} := Leafel.valid_eq (P := {validLambda gen t}) {h} {validProof gen known p}"], #[hv])

/-- That the result is valid, and satisfies `ensures`. -/
private def postcondition (gen : Gen) (sig : Signature) : String :=
  let valid := (sig.resultValidity gen (.var "result" sig.result)).toList
  conj ((valid ++ sig.ensures.map (·.prop)).map fun p => (p.real gen).prop 36)

/-- `∀ params, valid → requires → ... →` the routine returns a valid result satisfying `ensures`,
or `post` if there is one. -/
def CheckedRoutine.correct (gen : Gen) (r : CheckedRoutine)
    (post : Option String := none) : Array String :=
  let sig := r.sig
  (premises (sig.typeNames.map .type ++ sig.params.map (fun (x, t) => .var x t) ++
    (sig.paramValidity gen).map (fun (_, v) => .fact "" ((v.real gen).prop 26)) ++
    sig.requires.map fun p => .fact "" ((p.prop.real gen).prop 26))).toArray ++
  #[if let some post := post then sig.returns gen post
    else s!"∃ result, {sig.run gen} = pure result ∧ {postcondition gen sig}"]

/-- The theorems about a routine, and the proof that they make it correct. Routines
get their full names here, since a clause may be named after one. -/
def CheckedRoutine.prove (gen : Gen) (r : CheckedRoutine) : Array Obligation × Array String :=
  let sig := r.sig
  let post := postcondition gen sig
  let ss := r.subjects gen
  let setup := ss.toArray.flatMap (·.establish gen) ++
    if sig.types.isEmpty then #[] else #[applied "intro" (typeIntros sig.typeNames)]
  let self := s!"{gen.module}.{sig.name}"
  let go : G (Array String) := do
    let valid ← (sig.paramValidity gen).mapM fun (x, v) => freshValidity x v
    let pres ← sig.requires.mapM fun p => freshFact (p.prop.prop 26)
    let known := sig.typeNames.map Known.type ++ (sig.params.map fun (x, t) => Known.var x t) ++ valid ++ pres
    let body ← walk gen r known.toArray r.body fun known pos p => do
      let proofs ← sig.ensures.mapM fun q =>
        oblige r q.name .ensures q.pos s!"`{sig.name}` ensures `{q.text}`" pos "this result" known
          (q.prop.subst [("result", p)]).prop
      let valid := if gen.canBeInvalid sig.result then [validProof gen known p] else []
      return #[s!"exact {tuple (valid ++ proofs)}"]
    sig.requires.forM (obligeCalls r known.toArray)
    let resultValid := ((sig.resultValidity gen (.var "result" sig.result)).map fun v =>
      Known.validity "result" "_" v).toList
    let after := known ++ [.var "result" sig.result] ++ resultValid ++ sig.ensures.map fun q => .fact "" (q.prop.prop 26)
    sig.ensures.forM (obligeCalls r after.toArray)
    let xs := sig.params.map (·.1)
    let vs := valid.map (·.name)
    let shown := (valid.filter (·.shown)).map (·.name)
    let hs := pres.map (·.name)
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
      sig.requires.map (fun p => s!"{(p.prop.real gen).prop 26} →")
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
  (os, #[s!"theorem {sig.name}.sound"] ++ indent (indent hyps) ++ #[s!"    : {self}.Correct := by"] ++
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
