import Translator.Generate.Functions

/-! The theorems about each routine, and the proofs in `Soundness.lean` that they make
it correct and make its laws hold. -/

namespace Leafel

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
def Signature.given (module : String) (recs : List CheckedRecord) (sig : Signature) : List String :=
  sig.functionParams.map fun (f, t) => s!"∀ {f}' : {codeTy t}, ({agreement module recs f t}) →"

/-- `∀ params, valid → requires → ... →` the routine returns a valid result satisfying `ensures`,
or `post` if there is one. -/
def CheckedRoutine.correct (module : String) (recs : List CheckedRecord) (r : CheckedRoutine)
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
def CheckedRoutine.computed (module : String) (recs : List CheckedRecord) (r : CheckedRoutine) : String :=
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
def CheckedRoutine.prove (module : String) (recs : List CheckedRecord) (rs : List CheckedRoutine) (r : CheckedRoutine)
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
def CheckedRoutine.lawObligation (recs : List CheckedRecord) (rs : List CheckedRoutine) (r : CheckedRoutine) (law : Spec) : Obligation :=
  { owner := r.sig.name, name := s!"{r.sig.name}.{law.name}", kind := .satisfies, pos := law.pos,
    description := s!"`{r.sig.name}` satisfies `{law.text}`"
    common := premises ((r.lawSubjects recs rs [law]).flatMap (·.known recs)), paths := (law.paths.map (·.1)).toArray }

/-- The laws, about what the code computes. -/
def CheckedRoutine.lawful (module : String) (r : CheckedRoutine) : Array String :=
  #[conj <| r.laws.map fun law => match law.paths with
    | [(_, p)] => (p.real module).prop 36
    | ps => s!"({conj (ps.map fun (_, p) => s!"({(p.real module).prop})")})"]

/-- The proof that the theorems for a routine's laws make them true of the code. -/
def CheckedRoutine.proveLawful (module : String) (recs : List CheckedRecord) (rs : List CheckedRoutine) (r : CheckedRoutine) : Array String :=
  let ss := r.lawSubjects recs rs r.laws
  let laws := r.laws.map fun law =>
    applied (r.lawObligation recs rs law).hyp <| (r.lawSubjects recs rs [law]).flatMap fun s =>
      s.args module recs
  let hyps := r.laws.map (fun law => s!"({(r.lawObligation recs rs law).hyp} : {module}.{r.sig.name}.{law.name})") ++
    (hypotheses [] ss).map fun (h, p) => s!"({h} : {module}.{p})"
  #[s!"theorem {r.sig.name}.lawful"] ++ indent (indent hyps.toArray) ++
    #[s!"    : {module}.{r.sig.name}.Lawful := by"] ++
    indent ((ss.toArray.flatMap (·.establish module recs)).push s!"exact {tuple laws}")

end Leafel
