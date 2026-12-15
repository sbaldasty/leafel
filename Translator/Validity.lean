import Translator.Checked

/-! Validity: every value of a record type satisfies the record's invariant, and so does
every record inside a value. -/

namespace Leafel

mutual

/-- What it takes for `e`, of type `t`, to be valid: every record in it satisfies its
invariant. `none` if there is nothing to it. Where the type has type parameters and no
records, this is `Pure.valid`, which leaves the meaning open. Otherwise it is written out,
in the shape that `Leafel.Valid` gives it. -/
partial def Ty.validity (recs : List CheckedRecord) (t : Ty) (e : Pure) : Option Pure :=
  -- A function is valid if its results are, and those of some types always are.
  let result := t.uncurry.2
  if result.vars.isEmpty && !result.hasRecord then none else
  if !t.hasRecord then (if t.vars.isEmpty then none else some (.valid e)) else
  match t with
  | .int | .bool | .string => none
  | .var _ => some (.valid e)
  -- What makes a value of a type from Lean valid is up to Bridge/<Module>.lean, which says so
  -- for any choice of its type parameters. It matters only if they can be invalid.
  | .bridged _ args => if args.any (fun a => (a.validity recs (.var "x" a)).isSome) then some (.valid e) else none
  | .list u =>
    let x := e.freshFor "x"
    (u.validity recs (.var x u)).map fun p => .quant true x (.inr e) p
  | .record r args => do
    let some rd := recs.find? (·.name == r) | none
    let τ := rd.types.zip args
    let fields := rd.fields.map fun (f, ft) => (f, Pure.field e r f (ft.inst τ))
    -- A part for each field whose declared type can be invalid, so that this has the shape
    -- that `Leafel.Valid` gives the record whatever its type parameters stand for. Where the
    -- field is of a type that is always valid, the part says so.
    let fieldParts := rd.fields.filterMap fun (f, ft) =>
      if (ft.validity recs (.var f ft)).isNone then none else
      let v := Pure.field e r f (ft.inst τ)
      some <| match (ft.inst τ).validity recs v with
        | some p => (p, false)
        | none => (if (ft.inst τ).trivialValid recs then .bool true else .valid v, true)
    let invariant := rd.invariant.map fun c => (c.prop.instTypes τ).subst fields
    if invariant.isEmpty && fieldParts.all (·.2) then none else
    let parts := fieldParts.map (·.1) ++ invariant
    parts.getLast?.map fun last => parts.dropLast.foldr (.bin .and) last
  | .fn .. =>
    let (params, result) := t.uncurry
    let xs := params.zipIdx.map fun (p, i) => (e.freshFor (["x", "y", "z"].getD i s!"x{i + 1}"), p)
    let args := xs.map fun (x, p) => Pure.var x p
    (result.validity recs (.app e result args)).map fun goal =>
      xs.foldr (init := goal) fun (x, p) b =>
        .quant true x (.inl p) (match p.validity recs (.var x p) with | some v => .bin .imp v b | none => b)

/-- Is every value of this type valid, by definition? Then `Leafel.valid` means `True` for it.
For a list or a function, it means that each element or result is valid, and for a type
from Lean with type parameters, what Bridge/<Module>.lean says. -/
partial def Ty.trivialValid (recs : List CheckedRecord) : Ty → Bool
  | .int | .bool | .string | .bridged _ [] => true
  | .record r _ => match recs.find? (·.name == r) with
    | some rd => let t := Ty.record r (rd.types.map .var); (t.validity recs (.var "x" t)).isNone
    | none => true
  | _ => false

end

/-- Write out what can only be said once the types are known. That a value containing records
is valid becomes what their invariants say, and a predicate used at a type that contains
records is written out, so that its quantifiers say which records are valid. Other types
keep `Leafel.valid`, which means nothing for them: the generated statements must stay the same
as the generic ones, up to unfolding definitions. -/
partial def Pure.expand (recs : List CheckedRecord) (preds : List CheckedPredicate) : Pure → Pure
  | valid e =>
    let e := e.expand recs preds
    if !e.ty.hasRecord then valid e else
    match e.ty.validity recs e with
    | some p => p
    | none => if e.ty.trivialValid recs then .bool true else valid e
  | holds p args =>
    let args := args.map (expand recs preds)
    match preds.find? (·.name == p) with
    | some pd =>
      let τ := (pd.params.zip args).foldl (init := []) fun τ ((_, t), a) => (t.unify τ a.ty).getD τ
      let concrete (x : String) := match τ.lookup x with
        | some t => t.vars.isEmpty && t.hasRecord
        | none => false
      if pd.types.any concrete then
        ((pd.body.instTypes τ).subst ((pd.params.map (·.1)).zip args)).expand recs preds
      else holds p args
    | none => holds p args
  | e => e.mapChildren (expand recs preds)

private def Spec.expand (recs : List CheckedRecord) (preds : List CheckedPredicate) (s : Spec) : Spec := { s with
  prop := s.prop.expand recs preds
  duties := s.duties.map fun d => { d with prop := d.prop.expand recs preds } }

/-- `Signature.instTypes`, then what that makes it possible to write out. -/
def Signature.instExpand (recs : List CheckedRecord) (preds : List CheckedPredicate) (τ : Types) (sig : Signature) :
    Signature :=
  let sig := sig.instTypes τ
  { sig with requires := sig.requires.map (·.expand recs preds), ensures := sig.ensures.map (·.expand recs preds) }

/-- Can a value of this type be invalid? Then theorems assume that values of it are valid,
and the proofs show it. -/
def Ty.canBeInvalid (recs : List CheckedRecord) (t : Ty) : Bool := (t.validity recs (.var "x" t)).isSome

/-- Is the routine, passed as an argument, the same as a pure function? Only if every
argument it can be given is valid. Otherwise it is correct only for some. -/
def Signature.passedPure (recs : List CheckedRecord) (sig : Signature) : Bool :=
  sig.params.all fun (_, t) => !t.hasRecord || !t.canBeInvalid recs

end Leafel
