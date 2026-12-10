import Translator.Generate.Obligation

/-! Proofs that values are valid.

Every value of a record type satisfies the record's invariant, and so does every record
inside a value. Theorems assume this of what a routine is given and what its calls return,
and making a record has to show it. A type parameter could stand for a record, so theorems
take some meaning of validity for each, `Leafel.Valid`, assume it of the values they are
given, and promise it of the results. The soundness proofs show validity, following the
shape of the values. -/

namespace Leafel

/-- The parameters that have to be valid, and what that means. -/
def Signature.validity (recs : List CheckedRecord) (sig : Signature) : List (String × Pure) :=
  sig.params.filterMap fun (x, t) => (t.validity recs (.var x t)).map fun p => (x, p)

/-- What it means for the result of `sig` to be valid, if anything. -/
def Signature.resultValidity (recs : List CheckedRecord) (sig : Signature) (result : Pure) : Option Pure :=
  sig.result.validity recs result

/-- The routines that the invariants of a type call. -/
def Ty.invariantRoutines (recs : List CheckedRecord) (t : Ty) : List String :=
  ((t.validity recs (.var "x" t)).map (·.routines)).getD []

/-- The types of the values that the code of a routine works with. -/
private partial def Core.tys : Core → List Ty
  | .ret _ p => [p.ty]
  | .omitted .. => []
  | .call _ _ f _ k => (match f with | .routine sig => [sig.result] | .param _ _ t => [t] | _ => []) ++ k.tys
  | .letIn _ p k => p.ty :: k.tys
  | .assert _ k => k.tys
  | .make _ _ r ts _ k => .record r ts :: k.tys
  | .ite _ a b => a.tys ++ b.tys
  | .cases xs a _ _ b => xs.ty :: a.tys ++ b.tys
  | .join _ t a b => t :: a.tys ++ b.tys

/-- The routines that the invariants of the values in a routine call. -/
def CheckedRoutine.invariantRoutines (recs : List CheckedRecord) (r : CheckedRoutine) : List String :=
  ((r.sig.result :: r.sig.params.map (·.2)) ++ r.body.tys).flatMap (·.invariantRoutines recs) |>.eraseDups

/-- `P` in the lemmas about validity: what validity means for values of type `t`. -/
def validLambda (module : String) (recs : List CheckedRecord) (t : Ty) : String :=
  match t.validity recs (.var "v'" t) with
  | some p => s!"(fun (v' : {t.lean}) => {(p.renameRoutines fun f => s!"{module}.{f}.Value").prop})"
  | none => s!"(fun (v' : {t.lean}) => True)"

/-- Which arguments a valid function of type `t` must be given valid, for it to return a
valid result: all of them, as `Leafel.Valid` has it, unless the type has records in it and
validity is written out. Then only those that can be invalid. -/
def premised (recs : List CheckedRecord) (t : Ty) : List Bool :=
  t.uncurry.1.map fun p => !t.hasRecord || (p.validity recs (.var "x" p)).isSome

/-- A proof that a value of type `t` is valid where there is nothing to it, or where every
type parameter means `Leafel.Valid.trivial`. -/
partial def trivialProof (recs : List CheckedRecord) : Ty → String
  | .list u => s!"(fun _ _ => {trivialProof recs u})"
  | t@(.fn ..) =>
    let (params, result) := t.uncurry
    let n := params.length + ((premised recs t).filter id).length
    s!"(fun {" ".intercalate (List.replicate n "_")} => {trivialProof recs result})"
  -- A record with type parameters, at types that are always valid: the parts are those of
  -- its fields.
  | .record r args =>
    let rd := (recs.find? (·.name == r)).getD default
    let parts := rd.fields.filterMap fun (_, t) =>
      if (t.validity recs (.var "x" t)).isNone then none else some (trivialProof recs (t.inst (rd.types.zip args)))
    match parts with
    | [] => "trivial"
    | [p] => p
    | ps => s!"⟨{", ".intercalate ps}⟩"
  | _ => "trivial"

/-- Part `i` of a proof `p` of `n` things joined by `∧`. -/
private def part (p : String) (i n : Nat) : String :=
  if n ≤ 1 then p else
  s!"({p}){String.join (List.replicate i ".2")}{if i + 1 == n then "" else ".1"}"

/-- A proof that `e` is valid, from what is known about the variables in it. -/
partial def validProof (module : String) (recs : List CheckedRecord) (known : Array Known) (e : Pure) : String :=
  let lam := validLambda module recs
  let vp := validProof module recs known
  let elem := match e.ty with | .list t => t | t => t
  if (e.ty.validity recs e).isNone then trivialProof recs e.ty else
  match e with
  | .var x _ => (known.findSome? fun | .validity y n .. => if x == y then some n else none | _ => none).getD "(by assumption)"
  | .field a r f _ =>
    let rd := (recs.find? (·.name == r)).getD default
    let fields := rd.fields.filter fun (_, t) => (t.validity recs (.var "x" t)).isSome
    part (vp a) (fields.findIdx (·.1 == f)) (fields.length + rd.invariant.length)
  | .list _ es =>
    es.foldr (init := s!"(Leafel.valid_nil (P := {lam elem}))") fun e rest =>
      s!"(Leafel.valid_cons (P := {lam elem}) {vp e} {rest})"
  | .bin .cons a b => s!"(Leafel.valid_cons (P := {lam elem}) {vp a} {vp b})"
  | .bin .append a b => s!"(Leafel.valid_append (P := {lam elem}) {vp a} {vp b})"
  | .ite _ a b => s!"(Leafel.valid_ite (P := {lam e.ty}) {vp a} {vp b})"
  | _ => "(by assumption)"

end Leafel
