import Translator.Generate.Obligation

/-! Proofs that values are valid.

Every value of a record type satisfies the record's invariant, and so does every record
inside a value. Theorems assume this of what a routine is given and what its calls return,
and making a record has to show it. A type parameter could stand for a record, so theorems
take some meaning of validity for each, `Leafel.Valid`, assume it of the values they are
given, and promise it of the results. The soundness proofs show validity, following the
shape of the values. -/

namespace Leafel

open Text

/-- The parameters that have to be valid, and what that means. -/
def Signature.paramValidity (gen : Gen) (sig : Signature) : List (String × Pure) :=
  sig.params.filterMap fun (x, t) => (t.validity gen.records (.var x t)).map fun p => (x, p)

/-- What it means for the result of `sig` to be valid, if anything. -/
def Signature.resultValidity (gen : Gen) (sig : Signature) (result : Pure) : Option Pure :=
  sig.result.validity gen.records result

/-- The variant types whose values a value of type `t` may contain. Their validity isn't
written out, so their invariants don't show in it. -/
partial def Ty.variants (gen : Gen) (t : Ty) (seen : List String := []) : List CheckedRecord :=
  match t with
  | .list u => u.variants gen seen
  | .bridged _ args => args.flatMap (·.variants gen seen)
  | .record r args =>
    if seen.contains r then [] else
    let rd := gen.record r
    let τ := rd.types.zip args
    let inner := (rd.forms.flatMap (·.fields)).flatMap fun (_, ft) => (ft.inst τ).variants gen (r :: seen)
    (if rd.isVariant then [rd] else []) ++ inner ++ args.flatMap (·.variants gen (r :: seen))
  | _ => []

/-- The routines that the invariants of a type call. -/
def Ty.invariantRoutines (gen : Gen) (t : Ty) : List String :=
  (((t.validity gen.records (.var "x" t)).map (·.routines)).getD [] ++
    (t.variants gen).flatMap fun rd => rd.ctors.flatMap (·.invariant.flatMap (·.prop.routines))).eraseDups

/-- The types of the values that the code of a routine works with. -/
private def Core.tys (c : Core) : List Ty :=
  c.steps.flatMap fun
    | .ret _ p | .letIn _ p _ | .cases p .. => [p.ty]
    | .call _ _ (.routine sig) _ _ => [sig.result]
    | .call _ _ (.param _ _ t) _ _ | .join _ t _ _ => [t]
    | .make _ _ r _ ts _ _ => [.record r ts]
    | _ => []

/-- The routines that the invariants of the values in a routine call. -/
def CheckedRoutine.invariantRoutines (gen : Gen) (r : CheckedRoutine) : List String :=
  ((r.sig.result :: r.sig.params.map (·.2)) ++ r.body.tys).flatMap (·.invariantRoutines gen) |>.eraseDups

/-- `P` in the lemmas about validity: what validity means for values of type `t`. -/
def validLambda (gen : Gen) (t : Ty) : String :=
  match t.validity gen.records (.var "v'" t) with
  | some p => s!"(fun (v' : {t.lean}) => {(p.renameRoutines fun f => s!"{gen.module}.{f}.Value").prop})"
  | none => s!"(fun (v' : {t.lean}) => True)"

/-- A proof that a value of type `t` is valid where there is nothing to it, or where every
type parameter means `Leafel.Valid.trivial`. -/
partial def trivialProof (gen : Gen) : Ty → String
  | .list u => s!"(fun _ _ => {trivialProof gen u})"
  -- A record with type parameters, at types that are always valid: the parts are those of
  -- its fields.
  | .record r args =>
    let rd := gen.record r
    -- A variant type: each form is valid, whatever it is.
    if rd.recursive then "(Leafel.AllValid.all _)" else
    if rd.isVariant then s!"(by first | trivial | (rw [{r}.valid'def]; split <;> trivial))" else
    let parts := rd.fields.filterMap fun (_, t) =>
      if !gen.canBeInvalid t then none else some (trivialProof gen (t.inst (rd.types.zip args)))
    match parts with
    | [] => "trivial"
    | [p] => p
    | ps => s!"⟨{", ".intercalate ps}⟩"
  -- What Bridge/<Module>.lean says about a type from Lean with type parameters.
  | .bridged _ (_ :: _) => "(Leafel.AllValid.all _)"
  | _ => "trivial"

/-- Part `i` of a proof `p` of `n` things joined by `∧`. -/
def part (p : String) (i n : Nat) : String :=
  if n ≤ 1 then p else
  s!"({p}){String.join (List.replicate i ".2")}{if i + 1 == n then "" else ".1"}"

/-- A proof that `e` is valid, from what is known about the variables in it. -/
partial def validProof (gen : Gen) (known : Array Known) (e : Pure) : String :=
  let lam := validLambda gen
  let vp := validProof gen known
  let elem := match e.ty with | .list t => t | t => t
  if !gen.canBeInvalid e.ty then trivialProof gen e.ty else
  match e with
  | .var x _ => (known.findSome? fun | .validity y n .. => if x == y then some n else none | _ => none).getD "(by assumption)"
  | .field a r f _ =>
    let rd := gen.record r
    let fields := rd.fields.filter fun (_, t) => gen.canBeInvalid t
    part (vp a) (fields.findIdx (·.1 == f)) (fields.length + rd.invariant.length)
  | .list _ es =>
    es.foldr (init := s!"(Leafel.valid_nil (P := {lam elem}))") fun e rest =>
      s!"(Leafel.valid_cons (P := {lam elem}) {vp e} {rest})"
  | .bin .cons a b => s!"(Leafel.valid_cons (P := {lam elem}) {vp a} {vp b})"
  | .bin .append a b => s!"(Leafel.valid_append (P := {lam elem}) {vp a} {vp b})"
  | .ite _ a b => s!"(Leafel.valid_ite (P := {lam e.ty}) {vp a} {vp b})"
  -- A form without fields, which has no invariant.
  | .make _ (some _) _ [] => "trivial"
  | _ => "(by assumption)"

end Leafel
