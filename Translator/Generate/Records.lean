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
  Leafel.subjects gen "" (rd.invariant.flatMap (·.functions) ++ rd.fields.flatMap (·.2.invariantRoutines gen)) []

/-- The other routines that must be correct for the theorems about a record to mean anything. -/
def CheckedRecord.reliesOn (gen : Gen) (rd : CheckedRecord) : List String :=
  (rd.subjects gen).map (·.routine.sig.name)

/-- The theorems that the calls in a record's invariant are allowed: one for each clause of
each routine's `requires`, as in a contract. -/
def CheckedRecord.obligations (gen : Gen) (rd : CheckedRecord) : Array Obligation := Id.run do
  let duties := rd.invariant.flatMap (·.duties)
  if duties.isEmpty then return #[]
  let ss := rd.subjects gen
  -- The fields are variables, renamed where a function has the same name.
  let rec rename (fuel : Nat) (x : String) : String := match fuel with
    | 0 => x
    | fuel + 1 => if ss.any (·.routine.sig.name == x) then rename fuel (x ++ "'") else x
  let fields := rd.fields.map fun (f, t) => (f, rename (ss.length + 1) f, t)
  let σ := fields.map fun (f, y, t) => (f, Pure.var y t)
  let common := premises <| ss.flatMap (·.known gen) ++ rd.types.map Known.type ++
    fields.map (fun (_, y, t) => Known.var y t) ++
    fields.filterMap (fun (_, y, t) => (t.validity gen.records (.var y t)).map (Known.validity y "" ·)) ++
    rd.invariant.map fun c => Known.fact "" ((c.prop.subst σ).prop 26)
  let mut out : Array Obligation := #[]
  for d in duties do
    let name := s!"{rd.name}.calls_{d.routine}.{d.clause}"
    let path : Path := { pos := d.pos, note := s!"the call to `{d.routine}`", premises := [], goal := (d.prop.subst σ).prop }
    match out.findIdx? (·.name == name) with
    | some i => out := out.modify i fun o => if o.paths.any (·.goal == path.goal) then o else { o with paths := o.paths.push path }
    | none =>
      let description := s!"the invariant of `{rd.name}` calls `{d.routine}`, which requires `{d.text}`"
      out := out.push { owner := rd.name, name, kind := .requires, pos := d.pos, description, common, paths := #[path] }
  return out

/-- What it takes for a record to be valid, for type parameters that stand for it. With type
parameters of its own, it depends on what it takes for values of those to be valid. -/
def CheckedRecord.instance (gen : Gen) (rd : CheckedRecord) : String :=
  let ty := Ty.record rd.name (rd.types.map .var)
  let prop := match ty.validity gen.records (.var "x" ty) with
    | some p => (p.real gen).prop
    | none => "True"
  -- What a generic routine returns, as a function, needs a value of each type.
  let nonempty := if (ty.invariantRoutines gen).isEmpty then [] else rd.types.map fun x => s!"[Nonempty {x}]"
  let types := if rd.types.isEmpty then "" else
    s!"{" ".intercalate (typeBinders rd.types ++ nonempty ++ rd.types.map fun x => s!"[Leafel.Valid {x}]")} "
  lines #[s!"/-- What it takes for a `{rd.name}` to be valid. -/",
    s!"noncomputable instance {types}: Leafel.Valid {ty.showArg (qualify := true)} := ⟨fun x => {prop}⟩",
    -- Validity is written out wherever Leafel knows the type. A type from Lean may still say
    -- that a record in it is valid.
    s!"@[grind =] theorem {rd.name}.valid'def {types}(x : {ty.show (qualify := true)}) : Leafel.valid x = ({prop}) := rfl"]

end Leafel
