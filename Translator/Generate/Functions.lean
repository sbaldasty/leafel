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
  | .cases xs arms => .cases (xs.subst σ) (arms.map fun a => { a with body := a.body.value σ }) false
  | .omitted _ _ _ t => .default t
  | .join x _ m k => k.value ((x, m.value σ) :: σ)
  | .make _ x r c ts args k => k.value ((x, .make r c ts (args.map (·.subst σ))) :: σ)

def paramNames (sig : Signature) : List String := sig.params.map (·.1)

/-- The routine, applied to its parameters as a function. -/
def Signature.app (sig : Signature) : Pure :=
  .app (.routine sig.name sig.ty) sig.result (sig.params.map fun (x, t) => .var x t)

/-- The code of a routine, applied to its parameters. -/
def Signature.run (gen : Gen) (sig : Signature) : String :=
  applied s!"{gen.module}.{sig.name}" (sig.params.map (·.1))

/-- In the theorems, a routine is a variable named after its routine. Here it is the
function that the code computes, or, where it is a value, its code. -/
def Pure.real (gen : Gen) (p : Pure) : Pure :=
  p.renameRoutines (fun f => s!"{gen.module}.{f}.Value") fun f t => fnValue s!"{gen.module}.{f}" t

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

/-- What a routine returns where its arguments are `args`, which mention `vars`. -/
structure Equation where
  vars : List (String × Ty)
  args : List Pure
  value : Pure

/-- The body as equations: one for each form of each argument that a `match` takes apart,
before anything else branches. Where the routine calls itself, `simp` and `grind` can rewrite
with an equation about a form without going on forever, as they would with one about any
argument. -/
partial def Core.equations (vars : List (String × Ty)) (args : List Pure)
    (σ : List (String × Pure)) (c : Core) : List Equation :=
  let whole := [{ vars, args, value := c.value σ }]
  match c with
  | .letIn x p k => k.equations vars args ((x, p.subst σ) :: σ)
  | .call _ x f as k => k.equations vars args ((x, f.value (as.map (·.subst σ))) :: σ)
  | .make _ x r ctor ts as k => k.equations vars args ((x, .make r ctor ts (as.map (·.subst σ))) :: σ)
  | .assert _ k => k.equations vars args σ
  | .cases xs arms => match xs.subst σ with
    | .var v t =>
      if !vars.any (·.1 == v) then whole else
      arms.flatMap fun a =>
        let τ := [(v, t.ctorValue a.ctor (a.vars.map fun (y, u) => .var y u))]
        a.body.equations (vars.flatMap fun (y, u) => if y == v then a.vars else [(y, u)])
          (args.map (·.subst τ)) (τ ++ σ.map fun (x, e) => (x, e.subst τ))
    | _ => whole
  | _ => whole

/-- Is the equation about any arguments, rather than some of their forms? -/
def Signature.general (sig : Signature) (eq : Equation) : Bool :=
  eq.vars.map (·.1) == paramNames sig

/-- `∀ vars, valid → requires → f args = value`, on one line. -/
def Signature.equation (gen : Gen) (sig : Signature) (eq : Equation) : String :=
  let app := Pure.app (.routine sig.name sig.ty) sig.result eq.args
  if sig.general eq then sig.always gen fun _ => s!"{app.term 51} = {eq.value.term 51}" else
  let σ := (paramNames sig).zip eq.args
  " ".intercalate (premises (sig.typeNames.map .type ++ eq.vars.map (fun (x, t) => .var x t) ++
    (sig.paramValidity gen).map (fun (_, v) => .fact "" ((v.subst σ).prop 26)) ++
    sig.requires.map fun q => .fact "" ((q.prop.subst σ).prop 26)) ++
    [s!"{app.term 51} = {eq.value.term 51}"])

/-- The routines that a body calls, or that are values in it. -/
def Core.callees (c : Core) : List String :=
  c.steps.flatMap fun step =>
    (match step with | .call _ _ (.routine sig) _ _ => [sig.name] | _ => []) ++
      step.pures.flatMap fun p => p.valueRoutines.map (·.1)

/-- The other routines that `r` calls, or passes to a routine that might. -/
def CheckedRoutine.callees (r : CheckedRoutine) : List String :=
  r.body.callees.eraseDups.filter (· != r.sig.name)

/-- What the body of `r` says it returns: one equation, about any arguments, unless `r`
calls itself. One equation is easier for `grind` to use, since it needn't consider each form. -/
def CheckedRoutine.equations (r : CheckedRoutine) : List Equation :=
  let args := r.sig.params.map fun (x, t) => Pure.var x t
  if r.body.callees.contains r.sig.name then r.body.equations r.sig.params args []
  else [{ vars := r.sig.params, args, value := r.body.value [] }]

/-- A routine that a theorem treats as a function. -/
structure Subject where
  routine : CheckedRoutine
  /-- Is its body known? -/
  open_ : Bool
  /-- Are its laws known? -/
  lawful : Bool

def Spec.functions (s : Spec) : List String := s.prop.routines ++ s.duties.flatMap (·.prop.routines)

def Signature.functions (gen : Gen) (sig : Signature) : List String :=
  (sig.requires ++ sig.ensures).flatMap (·.functions) ++
    (sig.result :: sig.params.map (·.2)).flatMap (·.invariantRoutines gen)

/-- Is the routine a value somewhere, so that theorems know it as one? -/
def Gen.valuedRoutine (gen : Gen) (sig : Signature) : Bool := gen.valued.contains sig.name

/-- The routines that the invariants of records call. Validity, as `Leafel.Valid` has it for
records, uses what they really return, so a theorem that knows one as a function also knows
that it is that. -/
def Gen.inInvariants (gen : Gen) : List String :=
  (gen.records.flatMap fun rd => (Ty.record rd.name (rd.types.map .var)).invariantRoutines gen).eraseDups

def Core.asserts (c : Core) : List Spec :=
  c.steps.filterMap fun | .assert p _ => some p | _ => none

/-- The routines named in `known` and `opened`, and those needed to say what is known about
them, in order. The laws of `self` aren't known yet. -/
def subjects (gen : Gen) (self : String) (known opened : List String) : List Subject :=
  let ss := Prod.snd <| gen.routines.foldr (init := (known ++ opened, ([] : List Subject))) fun r (wanted, out) =>
    if !wanted.contains r.sig.name then (wanted, out) else
    let open_ := opened.contains r.sig.name
    let lawful := r.sig.name != self && !r.laws.isEmpty
    (wanted ++ r.sig.functions gen ++
      (if lawful then r.laws.flatMap (·.functions) else []) ++
      (if open_ then r.body.callees else []), 
      { routine := r, open_, lawful } :: out)
  ss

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

/-- That the routine, as a value, is defined at its parameters. -/
def Signature.allows (sig : Signature) : Pure :=
  .allows (.routine sig.name sig.ty) (sig.params.map fun (x, t) => .var x t)

/-- That the routine, as a function, is what its code returns, on one line. -/
def Signature.real (gen : Gen) (sig : Signature) : String :=
  " ".intercalate (premises (sig.typeNames.map .type ++ sig.params.map fun (x, t) => .var x t) ++
    [s!"{sig.app.term 51} = {(sig.app.real gen).term 51}"])

/-- A function, and what is known about it, as premises of a theorem. -/
def Subject.known (gen : Gen) (s : Subject) : List Known :=
  let sig := s.routine.sig
  let always (p : String) := s!"({sig.always gen fun _ => p})"
  -- A routine that is a value is defined wherever it may be called.
  let facts := (if gen.valuedRoutine sig then [always sig.allows.prop] else []) ++
    (if gen.inInvariants.contains sig.name then [s!"({sig.real gen})"] else []) ++
    (if s.open_ then s.routine.equations.map fun eq => s!"({sig.equation gen eq})" else []) ++ (sig.ensured gen).map (always ·.prop) ++
    if s.lawful then s.routine.laws.flatMap fun law => law.paths.map fun (_, p) => p.prop 26 else []
  .fn sig.name sig.typeNames sig.ty (gen.valuedRoutine sig) :: facts.map (.fact "")

/-- Steps that prove `Yields c (c.value σ)`, following the shape of the code. -/
private partial def Core.yields (gen : Gen) (σ : List (String × Pure)) : Core → Array String
  | .ret .. => #["exact Leafel.Yields.ret"]
  | .omitted .. => #["exact Leafel.Yields.omitted"]
  | .call _ x f args k =>
    let call := match f with
      | .routine _ => "Leafel.Yields.value"
      | .param .. => "Leafel.Yields.value"
      | .div => "Leafel.Yields.div"
      | .mod => "Leafel.Yields.mod"
    if k.returns x then #[s!"exact {call}"]
    else #[s!"refine Leafel.Yields.bind {call} ?_"] ++ k.yields gen ((x, f.value (args.map (·.subst σ))) :: σ)
  | .letIn x p k => #["yields_let"] ++ k.yields gen ((x, p.subst σ) :: σ)
  | .make _ x r c ts args k => #["yields_let"] ++ k.yields gen ((x, .make r c ts (args.map (·.subst σ))) :: σ)
  | .assert _ k => k.yields gen σ
  | .ite _ a b => #["refine Leafel.Yields.ite ?_ ?_"] ++ bullet (a.yields gen σ) ++ bullet (b.yields gen σ)
  | .cases _ arms =>
    #["yields_match"] ++ arms.toArray.flatMap fun a =>
      bullet ((if a.vars.isEmpty then #[] else #[s!"intro {" ".intercalate (a.vars.map (·.1))}"]) ++ a.body.yields gen σ)
  | .join x _ m k =>
    if k.returns x then m.yields gen σ else
    let v := m.value σ
    #[s!"refine Leafel.Yields.bind (a := {(v.real gen).term}) ?_ ?_"] ++ bullet (m.yields gen σ) ++ bullet (k.yields gen ((x, v) :: σ))

/-! ## Functions as arguments

A function that is an argument is a value, `Leafel.Fn1`, `Leafel.Fn2`, ...: its code. Code
and theorems see the same value, and a routine that takes functions is correct for any that
are defined where its `requires` says. A routine, as a value, is defined wherever its
`requires` holds and its arguments are valid. -/

/-- What a statement of correctness says of a routine's code. -/
def Signature.returns (gen : Gen) (sig : Signature) (post : String) : String :=
  s!"Leafel.Returns ({sig.run gen}) fun result => {post}"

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

/-- What `c'f` says of the function. -/
def Subject.result (gen : Gen) (s : Subject) (h : String) : String :=
  s!"({applied s!"{h}'{s.routine.sig.name}" (s.given gen)})"

/-- `c'f` applied, given what a fact about all calls to it is about. -/
def Subject.returns (gen : Gen) (s : Subject) : String :=
  s!"have h' := Leafel.Yields.value.returns {s.result gen "c"}; h'"

/-- Steps that establish `Subject.known` for the real function: `e'f` says that the code of
`f` computes it and meets its contract, `v'f` that, as a value, it is defined wherever it
may be called, `b'f` that it does what the body says, and `l'f'1'1` and so on are the laws. This uses `c'f`, which says
that `f` is correct, and `l'f`. -/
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
  -- What `c'f` says of the result: that it is valid, if it can be invalid, and `ensures`.
  let resultValid :=
    if !gen.canBeInvalid sig.result then trivialProof gen sig.result
    else if sig.ensures.isEmpty then "q" else "q.1"
  let valid := if !gen.valuedRoutine sig then #[] else
    #[s!"have v'{f} : {sig.always gen (which := real) fun _ => (real sig.allows).prop} :=",
      s!"  fun {" ".intercalate (s.binders gen)} => Leafel.Fn{sig.params.length}.allows_of (Leafel.Returns.mono {s.result gen "c"} fun _ q => {resultValid})"]
  #[s!"have e'{f} : {returns} :=",
    -- Without the `have`, Lean might run the code to make the types match.
    s!"  fun {" ".intercalate (s.binders gen)} => {s.returns gen}"] ++ valid ++
  (if !s.open_ then #[] else
    let params := premises (types.map .type ++ sig.params.map fun (x, t) => .var x t)
    #[s!"have y'{f} : {" ".intercalate params} Leafel.Yields ({self}) {value.term 1024} := by",
      s!"  {applied "intro" (typeIntros types ++ paramNames sig)}",
      s!"  unfold {gen.module}.{f}"] ++ indent (s.routine.body.yields gen []) ++
    #[s!"have b'{f} : {sig.always gen (which := real) fun app => s!"{(real app).term 51} = {value.term 51}"} :=",
      s!"  fun {" ".intercalate (s.binders gen)} => {applied s!"y'{f}" (types ++ paramNames sig)} _ ({applied s!"e'{f}" (s.given gen)}).1"]) ++
  if s.lawful then #[s!"have {tuple laws} := l'{f}"] else #[]

/-- A proof of one of the equations in `Subject.known`, from `b'f` at its arguments: the
`match` on a form that `b'f` has there is the equation's side. -/
def Subject.equationProof (gen : Gen) (s : Subject) (eq : Equation) : String :=
  let sig := s.routine.sig
  let f := sig.name
  if sig.general eq then s!"b'{f}" else
  let facts := sig.validNames gen ++ (sig.requires.zipIdx 1).map fun (_, i) => s!"h'{i}"
  let binders := typeIntros sig.typeNames ++ eq.vars.map (·.1) ++ facts
  let proof := applied s!"b'{f}" (sig.typeNames ++ eq.args.map (·.term 1024) ++ facts)
  if binders.isEmpty then s!"({proof})" else s!"(fun {" ".intercalate binders} => {proof})"

/-- The real function and the proofs of what is known about it, to apply a theorem to. -/
def Subject.args (gen : Gen) (s : Subject) : List String :=
  let sig := s.routine.sig
  let f := sig.name
  let qs := ((sig.ensured gen).zipIdx 1).map fun (_, i) => s!"q'{i}"
  let value := if gen.valuedRoutine sig then fnValue s!"{gen.module}.{f}" sig.ty else s!"{gen.module}.{f}.Value"
  let valid := if gen.valuedRoutine sig then [s!"v'{f}"] else []
  let real := if gen.inInvariants.contains sig.name
    then [s!"(fun {" ".intercalate (typeIntros sig.typeNames ++ paramNames sig)} => rfl)"] else []
  value :: valid ++ real ++ (if s.open_ then s.routine.equations.map (s.equationProof gen) else []) ++
  qs.map (fun q => s!"(fun {" ".intercalate (s.binders gen)} => have {tuple qs} := ({applied s!"e'{f}" (s.given gen)}).2; {q})") ++
  if s.lawful then (s.routine.laws.zipIdx 1).flatMap fun (law, i) =>
    (law.paths.zipIdx 1).map fun (_, j) => s!"l'{f}'{i}'{j}" else []

/-- What a soundness proof relies on: the name of each hypothesis, and what it says. -/
def hypotheses (callees : List String) (ss : List Subject) : List (String × String) :=
  ((callees ++ ss.map (·.routine.sig.name)).eraseDups.map fun f => (s!"c'{f}", s!"{f}.Correct")) ++
  (ss.filter (·.lawful)).map fun s => (s!"l'{s.routine.sig.name}", s!"{s.routine.sig.name}.Lawful")

/-- The other routines that must be correct for `r` to be correct and obey its laws. -/
def CheckedRoutine.reliesOn (gen : Gen) (r : CheckedRoutine) : List String :=
  (r.callees ++ (r.subjects gen ++ r.lawSubjects gen r.laws).map (·.routine.sig.name)).eraseDups.filter (· != r.sig.name)

end Leafel
