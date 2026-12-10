import Translator.Generate.ValidityProofs

/-! What the theorems know about the routines they treat as functions (`Subject`), and how
routines that take functions are proved correct. -/

namespace Leafel

/-! ## Routines as functions

Contracts and laws treat routines as functions. The theorems are stated for any functions
that behave like the routines, as far as the theorem is allowed to know: by their contracts
and laws, and by their bodies if a law names them. -/

def Callee.value : Callee → List Pure → Pure
  | .div, [a, b] => .bin .div a b
  | .mod, [a, b] => .bin .mod a b
  | .routine sig, args => .app (.routine sig.name sig.ty) sig.result args
  | .param f t result, args => .app (.var f t) result args
  | _, _ => .int 0

/-- A routine's result as a function of its parameters. Calls become applications, so
the same call always has the same value. (With a variable for each call, known only by
a contract, this could contradict itself.) `σ` has the values of the local variables. -/
partial def Core.value (σ : List (String × Pure)) : Core → Pure
  | .ret _ p => p.subst σ
  | .call _ x f args k => k.value ((x, f.value (args.map (·.subst σ))) :: σ)
  | .letIn x p k => k.value ((x, p.subst σ) :: σ)
  | .assert _ k => k.value σ
  | .ite c a b => .ite (c.subst σ) (a.value σ) (b.value σ)
  | .cases xs a h t b => .cases (xs.subst σ) (a.value σ) h t (b.value σ)
  | .omitted _ _ t => .default t
  | .join x _ m k => k.value ((x, m.value σ) :: σ)
  | .make _ x r ts args k => k.value ((x, .make r ts (args.map (·.subst σ))) :: σ)

def paramNames (sig : Signature) : List String := sig.params.map (·.1)

/-- The routine, applied to its parameters as a function. -/
def Signature.app (sig : Signature) : Pure :=
  .app (.routine sig.name sig.ty) sig.result (sig.params.map fun (x, t) => .var x t)

/-- The code of a routine, applied to its parameters. In theorems a function is an ordinary
one, so the code is given a version of it that always returns. -/
def Signature.run (module : String) (sig : Signature) : String :=
  applied s!"{module}.{sig.name}" <| sig.params.map fun (x, t) =>
    let ys := t.uncurry.1.zipIdx 1 |>.map fun (_, i) => s!"x'{i}"
    if ys.isEmpty then x else s!"(fun {" ".intercalate ys} => pure ({applied x ys}))"

/-- In the theorems, a routine is a variable named after its routine. Here it is the
function that the code computes. -/
def Pure.real (module : String) (p : Pure) : Pure := p.renameRoutines fun f => s!"{module}.{f}.Value"

/-- `∀ params, valid → requires → p`, on one line. -/
def Signature.always (recs : List CheckedRecord) (sig : Signature) (p : Pure → String) (which : Pure → Pure := id) : String :=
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

def CheckedRoutine.equation (r : CheckedRoutine) : String :=
  s!"{r.sig.app.term 51} = {(r.body.value []).term 51}"

partial def Core.callees : Core → List String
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
structure Subject where
  routine : CheckedRoutine
  /-- Is its body known? -/
  open_ : Bool
  /-- Are its laws known? -/
  lawful : Bool
  /-- Is it an argument of another routine, in a body that is known? -/
  passed : Bool
  /-- Is its body known, and does that follow only from a proof of what it computes? -/
  computes : Bool := false

def Spec.functions (s : Spec) : List String := s.prop.routines ++ s.duties.flatMap (·.prop.routines)

def Signature.functions (recs : List CheckedRecord) (sig : Signature) : List String :=
  (sig.requires ++ sig.ensures).flatMap (·.functions) ++
    (sig.result :: sig.params.map (·.2)).flatMap (·.invariantRoutines recs)

partial def Core.asserts : Core → List Spec
  | .ret .. | .omitted .. => []
  | .call _ _ _ _ k | .letIn _ _ k | .make _ _ _ _ _ k => k.asserts
  | .assert p k => p :: k.asserts
  | .ite _ a b | .cases _ a _ _ b | .join _ _ a b => a.asserts ++ b.asserts

/-- The routines named in `known` and `opened`, and those needed to say what is known about
them, in order. The laws of `self` aren't known yet. -/
def subjects (recs : List CheckedRecord) (rs : List CheckedRoutine) (self : String) (known opened : List String) : List Subject :=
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
def CheckedRoutine.subjects (recs : List CheckedRecord) (rs : List CheckedRoutine) (r : CheckedRoutine) : List Subject :=
  let callees := (rs.filter (r.callees.contains ·.sig.name)).flatMap fun f =>
    f.sig.functions recs ++ if f.laws.isEmpty then [] else [f.sig.name]
  Leafel.subjects recs rs r.sig.name (r.sig.functions recs ++ r.body.asserts.flatMap (·.functions) ++
    r.body.passed ++ callees ++ r.invariantRoutines recs) []

/-- The functions in the theorems for some of a routine's laws. -/
def CheckedRoutine.lawSubjects (recs : List CheckedRecord) (rs : List CheckedRoutine) (r : CheckedRoutine) (laws : List Spec) : List Subject :=
  Leafel.subjects recs rs r.sig.name [] (laws.flatMap (·.functions))

/-- What a law comes to: that its calls are allowed, and the law itself. -/
def Spec.paths (law : Spec) : List (Path × Pure) :=
  let duties := law.duties.foldl (init := []) fun out d =>
    if out.any (·.1.goal == d.prop.prop) then out
    else out ++ [({ pos := d.pos, note := s!"the call to `{d.routine}`", premises := [], goal := d.prop.prop : Path }, d.prop)]
  duties ++ [({ pos := law.pos, note := "the law", premises := [], goal := law.prop.prop }, law.prop)]

/-- A function, and what is known about it, as premises of a theorem. -/
def Subject.known (recs : List CheckedRecord) (s : Subject) : List Known :=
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
def Signature.functionParams (sig : Signature) : List (String × Ty) :=
  sig.params.filter (·.2 matches .fn ..)

/-- The parameters of a function of type `t`, named, and whether the function that is given
for it has to agree with the pure one there: where the argument is valid, if it can be invalid. -/
def agreeOn (recs : List CheckedRecord) (t : Ty) : List (String × Ty × Option Pure) :=
  t.uncurry.1.zipIdx.map fun (p, i) => (s!"x'{i + 1}", p, p.validity recs (.var s!"x'{i + 1}" p))

/-- `f'`, which the code of a routine is given for its parameter `f` of type `t`, agrees
with `f` on valid arguments. -/
def agreement (module : String) (recs : List CheckedRecord) (f : String) (t : Ty) : String :=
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
def Signature.returns (module : String) (sig : Signature) (post : String) : String :=
  if sig.higherOrder then s!"Leafel.ReturnsBoth ({sig.runWith module}) ({sig.run module}) fun result => {post}"
  else s!"Leafel.Returns ({sig.run module}) fun result => {post}"

/-- The function to give for a parameter of type `declared` of the routine called, in place of
`a`, and the proof that it agrees with the pure one. With `pure_`, a parameter of the caller
is given as its pure version. -/
def functionArg (module : String) (recs : List CheckedRecord) (rs : List CheckedRoutine)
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
def Subject.binders (recs : List CheckedRecord) (s : Subject) : List String :=
  s.routine.sig.typeNames.flatMap ([·, "_", "_"]) ++ paramNames s.routine.sig ++ s.routine.sig.validNames recs ++
    (s.routine.sig.requires.zipIdx 1).map fun (_, i) => s!"h'{i}"
def Subject.given (recs : List CheckedRecord) (s : Subject) : List String :=
  s.routine.sig.typeNames ++ paramNames s.routine.sig ++ s.routine.sig.validNames recs ++
    (s.routine.sig.requires.zipIdx 1).map fun (_, i) => s!"h'{i}"

/-- What `c'f` says of the function, or `k'f`. A routine that takes functions is given
the pure ones. -/
def Subject.result (recs : List CheckedRecord) (s : Subject) (h : String) : String :=
  let sig := s.routine.sig
  let pure_ := sig.functionParams.flatMap fun (f, t) =>
    let binders := (agreeOn recs t).flatMap fun (x, _, v) => x :: if v.isSome then ["_"] else []
    [pureVersion f t, s!"(fun {" ".intercalate binders} => rfl)"]
  let c := s!"({applied s!"{h}'{sig.name}" (s.given recs ++ pure_)})"
  if sig.higherOrder then s!"(Leafel.ReturnsBoth.snd {c})" else c

/-- `c'f` applied, given what a fact about all calls to it is about. -/
def Subject.returns (recs : List CheckedRecord) (s : Subject) : String :=
  s!"have h' := Leafel.Yields.value.returns {s.result recs "c"}; h'"

/-- Steps that establish `Subject.known` for the real function: `e'f` says that the code of
`f` computes it and meets its contract, `b'f` that it does what the body says, and `l'f'1'1`
and so on are the laws. This uses `c'f`, which says that `f` is correct, and `l'f`. -/
def Subject.establish (module : String) (recs : List CheckedRecord) (s : Subject) : Array String :=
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
def Subject.args (module : String) (recs : List CheckedRecord) (s : Subject) : List String :=
  let sig := s.routine.sig
  let f := sig.name
  let qs := ((sig.ensured recs).zipIdx 1).map fun (_, i) => s!"q'{i}"
  s!"{module}.{f}.Value" :: (if s.open_ then [s!"b'{f}"] else []) ++
  qs.map (fun q => s!"(fun {" ".intercalate (s.binders recs)} => have {tuple qs} := ({applied s!"e'{f}" (s.given recs)}).2; {q})") ++
  if s.lawful then (s.routine.laws.zipIdx 1).flatMap fun (law, i) =>
    (law.paths.zipIdx 1).map fun (_, j) => s!"l'{f}'{i}'{j}" else []

/-- What a soundness proof relies on: the name of each hypothesis, and what it says. -/
def hypotheses (callees : List String) (ss : List Subject) : List (String × String) :=
  ((callees ++ ss.map (·.routine.sig.name)).eraseDups.map fun f => (s!"c'{f}", s!"{f}.Correct")) ++
  (ss.filter (·.lawful)).map (fun s => (s!"l'{s.routine.sig.name}", s!"{s.routine.sig.name}.Lawful")) ++
  (ss.filter (·.computes)).map fun s => (s!"k'{s.routine.sig.name}", s!"{s.routine.sig.name}.Computes")

/-- The other routines that must be correct for `r` to be correct and obey its laws. -/
def CheckedRoutine.reliesOn (recs : List CheckedRecord) (rs : List CheckedRoutine) (r : CheckedRoutine) : List String :=
  (r.callees ++ (r.subjects recs rs ++ r.lawSubjects recs rs r.laws).map (·.routine.sig.name)).eraseDups.filter (· != r.sig.name)

end Leafel
