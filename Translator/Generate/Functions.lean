import Translator.Generate.ValidityProofs

/-! What the theorems know about the routines they treat as functions (`Subject`), and how
routines that take functions are proved correct. -/

namespace Leafel

open Text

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

/-- Names for the arguments of a function of type `t`: `x'1`, `x'2`, ... -/
def argNames (t : Ty) : List String := (List.range t.uncurry.1.length).map fun i => s!"x'{i + 1}"

/-- The pure version of the function `f` of type `t`, as code sees it. -/
def pureVersion (f : String) (t : Ty) : String :=
  let ys := argNames t
  s!"(fun {" ".intercalate ys} => pure ({applied f ys}))"

/-- The code of a routine, applied to its parameters. In theorems a function is an ordinary
one, so the code is given a version of it that always returns. -/
def Signature.run (gen : Gen) (sig : Signature) : String :=
  applied s!"{gen.module}.{sig.name}" <| sig.params.map fun (x, t) =>
    if t matches .fn .. then pureVersion x t else x

/-- In the theorems, a routine is a variable named after its routine. Here it is the
function that the code computes. -/
def Pure.real (gen : Gen) (p : Pure) : Pure := p.renameRoutines fun f => s!"{gen.module}.{f}.Value"

/-- `∀ params, valid → requires → p`, on one line. -/
def Signature.always (gen : Gen) (sig : Signature) (p : Pure → String) (which : Pure → Pure := id) : String :=
  " ".intercalate (premises (sig.typeNames.map .type ++ sig.params.map (fun (x, t) => .var x t) ++
    (sig.paramValidity gen).map (fun (_, v) => .fact "" ((which v).prop 26)) ++
    sig.requires.map fun q => .fact "" ((which q.prop).prop 26)) ++ [p sig.app])

/-- What a routine ensures, as a function: that its result is valid, and its `ensures`. -/
private def Signature.ensured (gen : Gen) (sig : Signature) : List Pure :=
  (sig.resultValidity gen sig.app).toList ++
  sig.ensures.map (·.prop.subst [("result", sig.app)])

/-- The names of the facts that the parameters are valid. -/
private def Signature.validNames (gen : Gen) (sig : Signature) : List String :=
  (sig.paramValidity gen).zipIdx.map fun (_, i) => s!"v'{i + 1}"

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
def CheckedRoutine.passesImpure (gen : Gen) (r : CheckedRoutine) : Bool :=
  r.body.passed.any fun g => !(gen.routine g).sig.passedPure gen.records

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

def Signature.functions (gen : Gen) (sig : Signature) : List String :=
  (sig.requires ++ sig.ensures).flatMap (·.functions) ++
    (sig.result :: sig.params.map (·.2)).flatMap (·.invariantRoutines gen)

partial def Core.asserts : Core → List Spec
  | .ret .. | .omitted .. => []
  | .call _ _ _ _ k | .letIn _ _ k | .make _ _ _ _ _ k => k.asserts
  | .assert p k => p :: k.asserts
  | .ite _ a b | .cases _ a _ _ b | .join _ _ a b => a.asserts ++ b.asserts

/-- The routines named in `known` and `opened`, and those needed to say what is known about
them, in order. The laws of `self` aren't known yet. -/
def subjects (gen : Gen) (self : String) (known opened : List String) : List Subject :=
  let ss := Prod.snd <| gen.routines.foldr (init := (known ++ opened, ([] : List Subject))) fun r (wanted, out) =>
    if !wanted.contains r.sig.name then (wanted, out) else
    let open_ := opened.contains r.sig.name
    let lawful := r.sig.name != self && !r.laws.isEmpty
    (wanted ++ r.sig.functions gen ++ (if lawful then r.laws.flatMap (·.functions) else []) ++
      (if open_ then r.body.callees else []), 
      { routine := r, open_, lawful, passed := false, computes := open_ && r.passesImpure gen } :: out)
  ss.map fun s => { s with passed := ss.any fun o => o.open_ && o.routine.body.passed.contains s.routine.sig.name }

/-- The functions in the theorems for a routine's contract. Other routines that it calls
don't have to be functions: their contracts say all there is to know. -/
def CheckedRoutine.subjects (gen : Gen) (r : CheckedRoutine) : List Subject :=
  let callees := (gen.routines.filter (r.callees.contains ·.sig.name)).flatMap fun f =>
    f.sig.functions gen ++ if f.laws.isEmpty then [] else [f.sig.name]
  Leafel.subjects gen r.sig.name (r.sig.functions gen ++ r.body.asserts.flatMap (·.functions) ++
    r.body.passed ++ callees ++ r.invariantRoutines gen) []

/-- The functions in the theorems for some of a routine's laws. -/
def CheckedRoutine.lawSubjects (gen : Gen) (r : CheckedRoutine) (laws : List Spec) : List Subject :=
  Leafel.subjects gen r.sig.name [] (laws.flatMap (·.functions))

/-- What a law comes to: that its calls are allowed, and the law itself. -/
def Spec.paths (law : Spec) : List (Path × Pure) :=
  let duties := law.duties.foldl (init := []) fun out d =>
    if out.any (·.1.goal == d.prop.prop) then out
    else out ++ [({ pos := d.pos, note := s!"the call to `{d.routine}`", premises := [], goal := d.prop.prop : Path }, d.prop)]
  duties ++ [({ pos := law.pos, note := "the law", premises := [], goal := law.prop.prop }, law.prop)]

/-- A function, and what is known about it, as premises of a theorem. -/
def Subject.known (gen : Gen) (s : Subject) : List Known :=
  let sig := s.routine.sig
  let always (p : String) := s!"({sig.always gen fun _ => p})"
  let facts := (if s.open_ then [always s.routine.equation] else []) ++ (sig.ensured gen).map (always ·.prop) ++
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
private partial def Core.yields (gen : Gen) (σ : List (String × Pure)) : Core → Array String
  | .ret .. => #["exact Leafel.Yields.ret"]
  | .omitted .. => #["exact Leafel.Yields.omitted"]
  | .call _ x f args k =>
    let call := match f with
      | .routine _ => callFact "Yields" "Leafel.Yields.value" args
      | .param .. => "Leafel.Yields.ret"
      | .div => "Leafel.Yields.div"
      | .mod => "Leafel.Yields.mod"
    if k.returns x then #[s!"exact {call}"]
    else #[s!"refine Leafel.Yields.bind {call} ?_"] ++ k.yields gen ((x, f.value (args.map (·.subst σ))) :: σ)
  | .letIn x p k => #["yields_let"] ++ k.yields gen ((x, p.subst σ) :: σ)
  | .make _ x r ts args k => #["yields_let"] ++ k.yields gen ((x, .make r ts (args.map (·.subst σ))) :: σ)
  | .assert _ k => k.yields gen σ
  | .ite _ a b => #["refine Leafel.Yields.ite ?_ ?_"] ++ bullet (a.yields gen σ) ++ bullet (b.yields gen σ)
  | .cases _ a h t b =>
    #["yields_match"] ++ bullet (a.yields gen σ) ++ bullet (#[s!"intro {h} {t}"] ++ b.yields gen σ)
  | .join x _ m k =>
    if k.returns x then m.yields gen σ else
    let v := m.value σ
    #[s!"refine Leafel.Yields.bind (a := {(v.real gen).term}) ?_ ?_"] ++ bullet (m.yields gen σ) ++ bullet (k.yields gen ((x, v) :: σ))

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
def agreeOn (gen : Gen) (t : Ty) : List (String × Ty × Option Pure) :=
  (argNames t).zip t.uncurry.1 |>.map fun (x, p) => (x, p, p.validity gen.records (.var x p))

/-- `f'`, which the code of a routine is given for its parameter `f` of type `t`, agrees
with `f` on valid arguments. -/
def agreement (gen : Gen) (f : String) (t : Ty) : String :=
  let xs := agreeOn gen t
  let pre := xs.map fun (x, p, v) =>
    s!"∀ {x} : {p.lean}," ++ (match v with | some v => s!" {(v.real gen).prop 26} →" | none => "")
  " ".intercalate (pre ++ [s!"{applied s!"{f}'" (xs.map (·.1))} = pure ({applied f (xs.map (·.1))})"])

/-- The code of a routine, given functions for its parameters that may fail. -/
private def Signature.runWith (gen : Gen) (sig : Signature) : String :=
  applied s!"{gen.module}.{sig.name}" (sig.params.map fun (x, t) => if t matches .fn .. then s!"{x}'" else x)

/-- What a statement of correctness says of a routine's code. -/
def Signature.returns (gen : Gen) (sig : Signature) (post : String) : String :=
  if sig.higherOrder then s!"Leafel.ReturnsBoth ({sig.runWith gen}) ({sig.run gen}) fun result => {post}"
  else s!"Leafel.Returns ({sig.run gen}) fun result => {post}"

/-- For the routine `g`, passed where a function of type `gty` is wanted: its signature, the
types its type parameters stand for, and proofs that its arguments are valid, where they can
be invalid. `proofs` has those that are known, by argument; the rest are trivial. -/
def Gen.passed (gen : Gen) (g : String) (gty : Ty) (proofs : List (Nat × String)) :
    Signature × List String × List String :=
  let gsig := (gen.routine g).sig
  let τ := (gsig.ty.unify [] gty).getD []
  let types := gsig.typeNames.map fun x => paren true ((τ.lookup x).getD (.var x)).lean
  let ips := gty.uncurry.1
  let valid := gsig.params.zipIdx.filterMap fun ((_, t), i) =>
    if gen.canBeInvalid t then some ((proofs.lookup i).getD (trivialProof gen (ips.getD i .int))) else none
  (gsig, types, valid)

/-- The function to give for a parameter of type `declared` of the routine called, in place of
`a`, and the proof that it agrees with the pure one. With `pure_`, a parameter of the caller
is given as its pure version. -/
def functionArg (gen : Gen) (declared : Ty) (a : Pure) (pure_ : Bool) : String × String :=
  let theirs := agreeOn gen declared
  let ws := theirs.zipIdx.filterMap fun ((_, _, v), i) => v.map fun _ => (i, s!"w'{i + 1}")
  let binders := theirs.zipIdx.flatMap fun ((x, _, _), i) => x :: (ws.lookup i).toList
  let proof (body : String) := s!"(fun {" ".intercalate binders} => {body})"
  -- A proof that argument `i`, of type `t`, is valid.
  let validArg (i : Nat) (t : Ty) := (ws.lookup i).getD (trivialProof gen t)
  match a with
  | .var f ft =>
    if pure_ then (pureVersion f ft, proof "rfl") else
    let ours := agreeOn gen ft
    (s!"{f}'", proof (applied s!"a'{f}" (ours.zipIdx.flatMap fun ((x, t, v), i) =>
      x :: if v.isSome then [validArg i t] else [])))
  | .routine g gty =>
    let (_, types, valid) := gen.passed g gty ws
    (s!"{gen.module}.{g}", proof s!"({applied s!"e'{g}" (types ++ theirs.map (·.1) ++ valid)}).1")
  | _ => ("_", "(by assumption)")

/-- What a fact about all calls to the function is about, after its types: its parameters, that
they are valid, and its `requires`. -/
private def Subject.callParts (gen : Gen) (s : Subject) : List String :=
  paramNames s.routine.sig ++ s.routine.sig.validNames gen ++
    (s.routine.sig.requires.zipIdx 1).map fun (_, i) => s!"h'{i}"

/-- Introduce type parameters, each with its `Nonempty` and `Leafel.Valid` instances. -/
def typeIntros (types : List String) : List String := types.flatMap ([·, "_", "_"])

/-- Name what a fact about all calls to the function is about, in a `fun`. -/
def Subject.binders (gen : Gen) (s : Subject) : List String :=
  typeIntros s.routine.sig.typeNames ++ s.callParts gen
/-- Apply a fact about all calls to the function to what `binders` names. -/
def Subject.given (gen : Gen) (s : Subject) : List String :=
  s.routine.sig.typeNames ++ s.callParts gen

/-- What `c'f` says of the function, or `k'f`. A routine that takes functions is given
the pure ones. -/
def Subject.result (gen : Gen) (s : Subject) (h : String) : String :=
  let sig := s.routine.sig
  let pure_ := sig.functionParams.flatMap fun (f, t) =>
    let binders := (agreeOn gen t).flatMap fun (x, _, v) => x :: if v.isSome then ["_"] else []
    [pureVersion f t, s!"(fun {" ".intercalate binders} => rfl)"]
  let c := s!"({applied s!"{h}'{sig.name}" (s.given gen ++ pure_)})"
  if sig.higherOrder then s!"(Leafel.ReturnsBoth.snd {c})" else c

/-- `c'f` applied, given what a fact about all calls to it is about. -/
def Subject.returns (gen : Gen) (s : Subject) : String :=
  s!"have h' := Leafel.Yields.value.returns {s.result gen "c"}; h'"

/-- Steps that establish `Subject.known` for the real function: `e'f` says that the code of
`f` computes it and meets its contract, `b'f` that it does what the body says, and `l'f'1'1`
and so on are the laws. This uses `c'f`, which says that `f` is correct, and `l'f`. -/
def Subject.establish (gen : Gen) (s : Subject) : Array String :=
  let sig := s.routine.sig
  let f := sig.name
  let real := Pure.real gen
  let self := sig.run gen
  let value := real (s.routine.body.value [])
  let returns := sig.always gen (which := real) fun app =>
    s!"{self} = pure {(real app).term 1024} ∧ {conj ((sig.ensured gen).map fun q => (real q).prop 36)}"
  let laws := s.routine.laws.zipIdx 1 |>.map fun (law, i) =>
    tuple ((law.paths.zipIdx 1).map fun (_, j) => s!"l'{f}'{i}'{j}")
  let types := sig.typeNames
  -- The routine at the types in scope.
  let at_ (g : String) := applied g (types.map fun x => s!"({x} := {x})")
  #[s!"have e'{f} : {returns} :=",
    -- Without the `have`, Lean might run the code to make the types match.
    s!"  fun {" ".intercalate (s.binders gen)} => {s.returns gen}"] ++
  -- Only a routine whose arguments are all valid is the same as a pure function.
  (if !s.passed || !sig.passedPure gen.records then #[] else
    let xs := " ".intercalate (paramNames sig)
    let generic := if types.isEmpty then "" else s!"∀ {" ".intercalate (implicitTypes types)}, "
    #[s!"have p'{f} : {generic}{at_ s!"{gen.module}.{f}"} = fun {xs} => pure ({at_ s!"{gen.module}.{f}.Value"} {xs}) := by",
      -- Any meaning of validity will do, and with this one every value is valid.
      let trivial := String.join (types.map fun x => s!"letI : Leafel.Valid {x} := Leafel.Valid.trivial {x}; ")
      let valid := (sig.params.filter (gen.canBeInvalid ·.2)).map fun (_, t) => trivialProof gen t
      s!"  {if types.isEmpty then "" else s!"{applied "intro" (types.flatMap ([·, "_"]))}; "}{trivial}funext {xs}; exact ({applied s!"e'{f}" (types ++ paramNames sig ++ valid)}).1"]) ++
  (if !s.open_ then #[] else if s.computes then
    #[s!"have b'{f} : {sig.always gen (which := real) fun app => s!"{(real app).term 51} = {value.term 51}"} :=",
      s!"  fun {" ".intercalate (s.binders gen)} => Leafel.Returns.computes {s.result gen "k"} ({applied s!"e'{f}" (s.given gen)}).1"]
  else
    let params := premises (types.map .type ++ sig.params.map fun (x, t) => .var x t)
    #[s!"have y'{f} : {" ".intercalate params} Leafel.Yields ({self}) {value.term 1024} := by",
      s!"  {applied "intro" (typeIntros types ++ paramNames sig)}",
      s!"  unfold {gen.module}.{f}"] ++ indent (s.routine.body.yields gen []) ++
    #[s!"have b'{f} : {sig.always gen (which := real) fun app => s!"{(real app).term 51} = {value.term 51}"} :=",
      s!"  fun {" ".intercalate (s.binders gen)} => {applied s!"y'{f}" (types ++ paramNames sig)} _ ({applied s!"e'{f}" (s.given gen)}).1"]) ++
  if s.lawful then #[s!"have {tuple laws} := l'{f}"] else #[]

/-- The real function and the proofs of what is known about it, to apply a theorem to. -/
def Subject.args (gen : Gen) (s : Subject) : List String :=
  let sig := s.routine.sig
  let f := sig.name
  let qs := ((sig.ensured gen).zipIdx 1).map fun (_, i) => s!"q'{i}"
  s!"{gen.module}.{f}.Value" :: (if s.open_ then [s!"b'{f}"] else []) ++
  qs.map (fun q => s!"(fun {" ".intercalate (s.binders gen)} => have {tuple qs} := ({applied s!"e'{f}" (s.given gen)}).2; {q})") ++
  if s.lawful then (s.routine.laws.zipIdx 1).flatMap fun (law, i) =>
    (law.paths.zipIdx 1).map fun (_, j) => s!"l'{f}'{i}'{j}" else []

/-- What a soundness proof relies on: the name of each hypothesis, and what it says. -/
def hypotheses (callees : List String) (ss : List Subject) : List (String × String) :=
  ((callees ++ ss.map (·.routine.sig.name)).eraseDups.map fun f => (s!"c'{f}", s!"{f}.Correct")) ++
  (ss.filter (·.lawful)).map (fun s => (s!"l'{s.routine.sig.name}", s!"{s.routine.sig.name}.Lawful")) ++
  (ss.filter (·.computes)).map fun s => (s!"k'{s.routine.sig.name}", s!"{s.routine.sig.name}.Computes")

/-- The other routines that must be correct for `r` to be correct and obey its laws. -/
def CheckedRoutine.reliesOn (gen : Gen) (r : CheckedRoutine) : List String :=
  (r.callees ++ (r.subjects gen ++ r.lawSubjects gen r.laws).map (·.routine.sig.name)).eraseDups.filter (· != r.sig.name)

end Leafel
