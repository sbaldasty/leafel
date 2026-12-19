import Translator.Generate.Soundness

/-! The theorems that belong to a record.

An invariant may call routines that have a `requires`, as a contract may, and the calls must
be allowed. That is up to the record, which has theorems of its own: they are about any fields
that are valid and satisfy the invariant, and know the routines called by their contracts and
laws. Nothing else depends on them, as with the calls in a contract. -/

namespace Leafel

open Text

/-- The functions in the theorems about a record: those that its invariant calls, and those
that say which of its fields are valid. -/
def CheckedRecord.subjects (gen : Gen) (rd : CheckedRecord) : List Subject :=
  Leafel.subjects gen "" (rd.forms.flatMap fun f =>
    f.invariant.flatMap (·.functions) ++ f.fields.flatMap (·.2.invariantRoutines gen)) []

/-- The other routines that must be correct for the theorems about a record to mean anything. -/
def CheckedRecord.reliesOn (gen : Gen) (rd : CheckedRecord) : List String :=
  (rd.subjects gen).map (·.routine.sig.name)

/-- The theorems that the calls in a record's invariant are allowed: one for each clause of
each routine's `requires`, as in a contract. For a variant type, each form is a path of its
own, which knows that form's fields. -/
def CheckedRecord.obligations (gen : Gen) (rd : CheckedRecord) : Array Obligation := Id.run do
  if rd.forms.all (·.invariant.all (·.duties.isEmpty)) then return #[]
  let ss := rd.subjects gen
  -- The fields are variables, renamed where a function has the same name.
  let rec rename (fuel : Nat) (x : String) : String := match fuel with
    | 0 => x
    | fuel + 1 => if ss.any (·.routine.sig.name == x) then rename fuel (x ++ "'") else x
  let mut out : Array Obligation := #[]
  for form in rd.forms do
    let fields := form.fields.map fun (f, t) => (f, rename (ss.length + 1) f, t)
    let σ := fields.map fun (f, y, t) => (f, Pure.var y t)
    let known := fields.map (fun (_, y, t) => Known.var y t) ++
      fields.filterMap (fun (_, y, t) => (t.validity gen.records (.var y t)).map (Known.validity y "" ·)) ++
      form.invariant.map fun c => Known.fact "" ((c.prop.subst σ).prop 26)
    let shared := ss.flatMap (·.known gen) ++ rd.types.map Known.type
    let (common, here) := if rd.isVariant then (premises shared, premises known) else (premises (shared ++ known), [])
    for d in form.invariant.flatMap (·.duties) do
      let name := s!"{rd.name}.calls_{d.routine}.{d.clause}"
      let path : Path := { pos := d.pos, note := s!"the call to `{d.routine}`", premises := here, goal := (d.prop.subst σ).prop }
      match out.findIdx? (·.name == name) with
      | some i => out := out.modify i fun o =>
        if o.paths.any fun p => p.goal == path.goal && p.premises == path.premises then o else { o with paths := o.paths.push path }
      | none =>
        let description := d.description s!"the invariant of `{rd.name}`"
        out := out.push { owner := rd.name, name, kind := .requires, pos := d.pos, description, common, paths := #[path] }
  return out

/-- Where validity is a part of the same type, as `Leafel.valid left` is in a `Tree`, the
same, in `valid'`, the recursive definition of what it takes for a `Tree` to be valid. -/
private partial def selfValid (self : Ty) : Pure → Pure
  | .valid (.var x t) => .valid (.var (if t == self then s!"{x}'self" else x) t)
  | e => e.mapChildren (selfValid self)

/-- The variables whose validity `selfValid` renames, as `x` in `∀ x ∈ kids, Leafel.valid x`. -/
private partial def selfValids (self : Ty) : Pure → List String
  | .valid (.var x t) => if t == self then [x] else []
  | e => e.children.flatMap (selfValids self)

/-- For a variant type that contains itself: `valid'`, the recursive definition of what it
takes for a value to be valid, the instance, and the lemmas. Where every value of its fields is
valid, so is every value of it, by induction: an instance of `Leafel.AllValid` says so. And
`grind` knows the size of each form, which may be the measure of a routine that terminates. -/
private def recursiveInstance (gen : Gen) (rd : CheckedRecord) (ty : Ty) (types : String)
    (arms : List (Bool × Case Pure)) (prop : String) (forms : Array String) : String :=
  let recurse (a : Case Pure) : String :=
    (selfValids ty a.body).foldl (init := ((selfValid ty a.body).real gen).prop) fun s x =>
      s.replace s!"Leafel.valid {x}'self" s!"{rd.name}.valid' {x}"
  let cases := arms.toArray.map fun (_, a) => s!"  | {applied ("." ++ a.ctor) (a.vars.map (·.1))} => {recurse a}"
  -- With every value of the types it stands for valid.
  let allValid := (Ty.record rd.name (rd.types.map fun _ => .int)).validity gen.records (.var "x" ty) |>.isNone
  let allTypes := if rd.types.isEmpty then "" else
    s!"{" ".intercalate (typeBinders rd.types ++ rd.types.map (fun x => s!"[Leafel.Valid {x}]") ++ rd.types.map fun x => s!"[Leafel.AllValid {x}]")} "
  -- By induction, as Lean can't do with `induction` for a type that contains itself in a list.
  let induction := rd.ctors.toArray.map fun c =>
    let haves := c.fields.filterMap fun (f, t) =>
      if t == ty then some s!"have := {rd.name}.valid'all {f}; "
      else if t == .list ty then some s!"have := fun x (_ : x ∈ {f}) => {rd.name}.valid'all x; "
      else none
    s!"  | .{applied c.name (c.fields.map (·.1))} => by {String.join haves}grind [Leafel.AllValid.all]"
  lines <| #[s!"/-- What it takes for a `{rd.name}` to be valid. -/",
    s!"noncomputable def {rd.name}.valid' {types}: {ty.lean} → Prop"] ++ cases ++
    #[s!"noncomputable instance {types}: Leafel.Valid {ty.leanArg} := ⟨{rd.name}.valid'⟩"] ++
    forms ++
    #[s!"theorem {rd.name}.valid'def {types}(x : {ty.lean}) : Leafel.valid x = ({prop}) := by cases x <;> grind"] ++
    (if allValid then #[s!"theorem {rd.name}.valid'all {allTypes}: (x : {ty.lean}) → Leafel.valid x"] ++ induction ++
      #[s!"instance {allTypes}: Leafel.AllValid {ty.leanArg} := ⟨{rd.name}.valid'all⟩"] else #[]) ++
    (rd.ctors.filter (!·.fields.isEmpty)).toArray.map (fun c => s!"attribute [grind =] {rd.name}.{c.name}.sizeOf_spec") ++
    -- So that a list made of parts, as `[a]` from `Add a b`, is smaller than the whole.
    #[s!"theorem {rd.name}.sizeOf'pos {typeBinders rd.types |> " ".intercalate}{if rd.types.isEmpty then "" else " "}(x : {ty.lean}) : 0 < sizeOf x := by cases x <;> simp <;> omega",
      s!"grind_pattern {rd.name}.sizeOf'pos => sizeOf x"]

/-- What it takes for a record to be valid, for type parameters that stand for it. With type
parameters of its own, it depends on what it takes for values of those to be valid. A variant
type has a lemma for each form, as in `Shape.valid'Circle`, which the proofs use: elsewhere,
validity isn't written out for it, since Lean can't always tell that two `match`es agree. -/
def CheckedRecord.instance (gen : Gen) (rd : CheckedRecord) : String :=
  let ty := Ty.record rd.name (rd.types.map .var)
  let arms := rd.formValidity gen.records (rd.types.map .var)
  let prop := if rd.isVariant then ((Pure.cases (.var "x" ty) (arms.map (·.2))).real gen).prop else
    match ty.validity gen.records (.var "x" ty) with
    | some p => (p.real gen).prop
    | none => "True"
  -- What a generic routine returns, as a function, needs a value of each type.
  let nonempty := if (ty.invariantRoutines gen).isEmpty then [] else rd.types.map fun x => s!"[Nonempty {x}]"
  let types := if rd.types.isEmpty then "" else
    s!"{" ".intercalate (typeBinders rd.types ++ nonempty ++ rd.types.map fun x => s!"[Leafel.Valid {x}]")} "
  let forms := arms.toArray.map fun (_, a) =>
    let value := s!"({applied (leanCtor rd.name a.ctor) (a.vars.map (·.1))} : {ty.lean})"
    -- Unfolding the recursive definition once.
    let proof := if rd.recursive then
      s!"by rw [show Leafel.valid {value} = {rd.name}.valid' {value} from rfl, {rd.name}.valid'] <;> rfl" else "rfl"
    s!"@[grind =] theorem {rd.name}.valid'{a.ctor} {types}{binders a.vars}{if a.vars.isEmpty then "" else " "}: Leafel.valid {value} = ({(a.body.real gen).prop}) := {proof}"
  if rd.recursive then recursiveInstance gen rd ty types arms prop forms else
  lines <| #[s!"/-- What it takes for a `{rd.name}` to be valid. -/",
    s!"noncomputable instance {types}: Leafel.Valid {ty.leanArg} := ⟨fun x => {prop}⟩",
    -- Validity is written out wherever Leafel knows the type. A type from Lean may still say
    -- that a record in it is valid.
    s!"{if rd.isVariant then "" else "@[grind =] "}theorem {rd.name}.valid'def {types}(x : {ty.lean}) : Leafel.valid x = ({prop}) := rfl"] ++
    (if rd.isVariant then forms else #[])

end Leafel
