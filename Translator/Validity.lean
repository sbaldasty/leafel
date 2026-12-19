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
  -- Every function is valid: where it is defined is up to `allows`.
  if t matches .fn .. then none else
  if !t.hasRecord then (if t.dataVars.isEmpty then none else some (.valid e)) else
  match t with
  | .int | .bool | .string | .fn .. => none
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
    -- A variant type: its `Leafel.Valid` instance says what each form needs, which is what
    -- a record of its fields would. Lean can't always see that two `match`es are the same.
    -- In a recursive type, a part of the same type is valid if the rest is.
    if rd.isVariant then
      let inner := if rd.recursive then recs.filter (·.name != r) else recs
      return ← if (rd.formValidity inner args).all (·.1) then none else some (.valid e)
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

/-- The parts of what it takes for a value of the form `c` to be valid, where `vars` are its
fields and `τ` says what the type parameters stand for: for each field whose declared type can be
invalid, its validity, and then each clause of the invariant. A field's part comes with its
index, and whether it is `True` because the field's type is always valid. -/
partial def CheckedCtor.validParts (recs : List CheckedRecord) (τ : Types) (c : CheckedCtor)
    (vars : List (String × Ty)) : List (Pure × Option (Nat × Bool)) :=
  let fields := (c.fields.zip vars).zipIdx.filterMap fun (((f, ft), (x, t)), i) =>
    if (ft.validity recs (.var f ft)).isNone then none else
    some <| match t.validity recs (.var x t) with
      | some p => (p, some (i, false))
      | none => (if t.trivialValid recs then .bool true else .valid (.var x t), some (i, true))
  let σ := (c.fields.map (·.1)).zip (vars.map fun (x, t) => Pure.var x t)
  fields ++ c.invariant.map fun cl => ((cl.prop.instTypes τ).subst σ, none)

/-- What it takes for a value of each form of the variant type `rd` to be valid, where its type
parameters stand for `args`, with the fields named as declared: whether there is nothing to
it, and the case of a `match`. -/
partial def CheckedRecord.formValidity (recs : List CheckedRecord) (rd : CheckedRecord) (args : List Ty) :
    List (Bool × Case Pure) :=
  let τ := rd.types.zip args
  rd.ctors.map fun c =>
    let vars := c.fields.map fun (f, ft) => (f, ft.inst τ)
    let parts := c.validParts recs τ vars
    let all := parts.map (·.1)
    let body := match all.getLast? with
      | some last => all.dropLast.foldr (.bin .and) last
      | none => .bool true
    (parts.all (·.2.any (·.2)), { ctor := c.name, vars, body })

/-- Is every value of this type valid, by definition? Then `Leafel.valid` means `True` for it.
For a list, it means that each element is valid, and for a type from Lean with type
parameters, what Bridge/<Module>.lean says. -/
partial def Ty.trivialValid (recs : List CheckedRecord) : Ty → Bool
  | .int | .bool | .string | .fn .. | .bridged _ [] => true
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
      if pd.types.any concrete && !pd.recursive then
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

end Leafel
