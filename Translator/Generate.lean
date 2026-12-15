import Translator.Generate.Records

/-! Generating Lean. Each source module `Demo` becomes three files:

* `Generated/Demo/Code.lean`: the program. It contains no proofs.
* `Generated/Demo/Theorems.lean`: the statements to be proved, and nothing else.
* `Generated/Demo/Soundness.lean`: proofs that the small theorems about each
  routine add up to the correctness of its code, and that its laws hold of the code.
  Lean checks these, so a mistake in how this file chooses the theorems can't make a
  wrong program look verified.

The output depends only on the source text and never on line numbers, so that
moving code around doesn't change it. -/

namespace Leafel

open Text

/-- Something that a module declares `from Lean`. -/
structure LeanDecl where
  name : String
  pos : Pos
  /-- A start for its definition, in the namespace `<Module>.Bridge`. -/
  stub : String
  /-- For a type with type parameters, a start for the instances that say which of its
  values are valid. -/
  validity : String := ""
  deriving Inhabited

structure Output where
  code : String
  theorems : String
  soundness : String
  obligations : Array Obligation
  /-- Combines all the proofs into proofs of `goals`. -/
  combined : String
  /-- What has to be proved in the end, without the module. -/
  goals : List String
  /-- What the module declares `from Lean`, types first. -/
  fromLean : List LeanDecl
  /-- A start for the Lean file that defines what the module declares `from Lean`, if it
  declares anything. -/
  bridge : Option String

private def statement (doc name : String) (body : Array String) : String :=
  -- Source text quoted in the comment must not be able to end it.
  lines <| #[s!"/-- {doc.replace "-/" "- /"} -/", s!"def {name} : Prop :="] ++ indent body

private def CheckedPredicate.lean (p : CheckedPredicate) : String :=
  let valid := p.types.map fun x => s!"[Leafel.Valid {x}]"
  lines #[s!"abbrev {applied s!"Predicate.{p.name}" (typeBinders p.types ++ valid)} {binders p.params} : Prop :=", s!"  {p.body.prop}"]

/-- The parameters of something from Lean, as the Lean definition takes them: each function
is followed by its domain, named with `domain`. Without `qualify`, types from Lean are
written as in the namespace `Bridge`. -/
private def CheckedBridged.leanParams (b : CheckedBridged) (domain : String → String) (qualify := true) :
    List (String × String) :=
  b.params.flatMap fun (x, t) =>
    let (params, _) := t.uncurry
    if params.isEmpty then [(x, t.show qualify)] else
    [(x, t.show qualify), (domain x, " → ".intercalate (params.map (·.show qualify) ++ ["Prop"]))]

private def CheckedBridged.resultLean (b : CheckedBridged) (qualify := true) : String :=
  (b.result.map (·.show qualify)).getD "Prop"

private def CheckedBridged.kind (b : CheckedBridged) : String := if b.result.isSome then "function" else "predicate"

/-- That the Lean definition has the type that the source declares. -/
private def CheckedBridged.check (module : String) (b : CheckedBridged) : String :=
  let ps := b.leanParams (s!"dom'{·}")
  let valid := b.types.map fun x => s!"[Leafel.Valid {x}]"
  lines #[s!"-- The {b.kind} `{b.name}` comes from Lean: Bridge/{module}.lean must define it with this type.",
    s!"example {" ".intercalate (implicitTypes b.types ++ valid ++ ps.map fun (x, t) => s!"({x} : {t})")} : {b.resultLean} :=",
    s!"  {applied s!"Bridge.{b.name}" (ps.map (·.1))}"]

/-- That the Lean definition of a type is one, and has a value. Every value of a type
without type parameters is valid. One with them says which are, for any choice of them, and
that all are when all values of those types are. -/
private def CheckedLeanType.lean (module : String) (t : CheckedLeanType) : String :=
  let ty := Ty.bridged t.name (t.types.map .var)
  let binders (bs : List String) := String.join (bs.map (s!" {·}"))
  let nonempty := s!"example{binders (implicitTypes t.types)} : Nonempty ({ty.lean} : Type) := inferInstance"
  if t.types.isEmpty then
    lines #[s!"-- The type `{t.name}` comes from Lean: Bridge/{module}.lean must define it, and it must have a value.",
      nonempty,
      "",
      s!"/-- Every value of a type from Lean without type parameters is valid. -/",
      s!"instance : Leafel.Valid {ty.showArg true} := ⟨fun _ => True⟩",
      s!"instance : Leafel.AllValid {ty.showArg true} := ⟨fun _ => trivial⟩"]
  else
    let valid := typeBinders t.types ++ t.types.map (s!"[Leafel.Valid {·}]")
    lines #[s!"-- The type `{t.name}` comes from Lean: Bridge/{module}.lean must define it, it must have a value,",
      "-- and it must say which values are valid, and that all are when all values of its type parameters are.",
      nonempty,
      s!"example{binders valid} : Leafel.Valid {ty.showArg true} := inferInstance",
      s!"example{binders (valid ++ t.types.map (s!"[Leafel.AllValid {·}]"))} : Leafel.AllValid {ty.showArg true} := inferInstance"]

/-- Does the module use anything from Lean? -/
def CheckedFile.usesLean (f : CheckedFile) : Bool := !f.leanTypes.isEmpty || !f.bridged.isEmpty

/-- A start for the definition of something from Lean, in the namespace `Bridge`. -/
private def CheckedBridged.stub (b : CheckedBridged) : String :=
  let taken := b.params.map (·.1)
  let rec name (fuel : Nat) (x : String) : String :=
    match fuel with
    | 0 => x
    | fuel + 1 => if taken.contains x then name fuel (x ++ "'") else x
  let ps := b.leanParams (qualify := false) fun x => name (taken.length + 1) s!"{x}_dom"
  lines #[s!"abbrev {applied b.name (typeBinders b.types ++ ps.map fun (x, t) => s!"({x} : {t})")} : {b.resultLean false} :=",
    "  sorry"]

private def CheckedLeanType.stub (t : CheckedLeanType) : String :=
  let ty := Ty.bridged t.name (t.types.map .var)
  lines #[s!"abbrev {applied t.name (t.types.map fun x => s!"({x} : Type)")} : Type :=", "  sorry",
    "", s!"instance{String.join ((typeBinders t.types).map (s!" {·}"))} : Nonempty {ty.showArg} :=", "  sorry"]

/-- For a type with type parameters, a start for the instances that say which values are
valid. -/
private def CheckedLeanType.validityStub (t : CheckedLeanType) : String :=
  if t.types.isEmpty then "" else
  let ty := Ty.bridged t.name (t.types.map .var)
  let valid := typeBinders t.types ++ t.types.map (s!"[Leafel.Valid {·}]")
  let params := ", ".intercalate (t.types.map (s!"`{·}`"))
  lines #[s!"/-- Which values are valid: usually those whose parts of type {params} are. -/",
    s!"instance{String.join (valid.map (s!" {·}"))} : Leafel.Valid {ty.showArg} :=", "  sorry", "",
    s!"/-- All are when all values of type {params} are. -/",
    s!"instance{String.join ((valid ++ t.types.map (s!"[Leafel.AllValid {·}]")).map (s!" {·}"))} : Leafel.AllValid {ty.showArg} :=",
    "  sorry"]

/-- Definitions in the namespace where Theorems.lean looks for what comes from Lean. -/
def bridgeSection (module : String) (defs : List String) : String :=
  "\n\n".intercalate ([s!"namespace {module}.Bridge"] ++ defs ++ [s!"end {module}.Bridge"])

/-- A start for the file that defines what `source` declares `from Lean`. -/
private def bridgeFile (module : String) (decls : List LeanDecl) : String :=
  "\n\n".intercalate [
    s!"import Generated.{module}.Code",
    lines #[s!"/-! The types, predicates and functions that src/{module}.leafel declares `from Lean`. Each",
      s!"needs a definition here, in the namespace `{module}.Bridge`, with the type that the source",
      "declares. A parameter that is a function comes with its domain, which holds for the",
      "arguments that are valid and meet the function's `requires`. A type with type parameters",
      "says which of its values are valid (`Leafel.Valid`), and that all are when all values of",
      "those types are (`Leafel.AllValid`); with a `@[grind =]` lemma that says what validity",
      "means, `leafel_auto` can use it. With `abbrev`, `leafel_auto` sees through a",
      "definition; with `def`, that is left to you.",
      "",
      "This file is yours: `leafel gen` only writes it if it is missing. -/"],
    bridgeSection module (decls.map (·.stub))] ++ "\n"

def generate (module : String) (source : CheckedFile) : Output := Id.run do
  let fromLean := source.leanTypes.map (fun t =>
      { name := t.name, pos := t.pos, stub := s!"{t.stub}{if t.types.isEmpty then "" else "\n\n"}{t.validityStub}",
        validity := t.validityStub }) ++
    source.bridged.map fun b => { name := b.name, pos := b.pos, stub := b.stub : LeanDecl }
  let gen : Gen := { module, records := source.records, routines := source.routines }
  let file (what : String) (imports : List String) (body : List String) (options : List String := []) : String :=
    "\n\n".intercalate <|
      [s!"-- {what}\n-- Generated by `leafel gen` from src/{gen.module}.leafel. Do not edit.",
       "\n".intercalate (imports.map ("import " ++ ·)), s!"namespace {gen.module}",
       "\n".intercalate ("set_option linter.unusedVariables false" :: options)] ++ body ++ [s!"end {gen.module}\n"]
  let proved := gen.routines.map fun r => (r, r.prove gen)
  -- Routines whose bodies laws see, but only through what they compute.
  let computing := gen.routines.filter fun f => gen.routines.any fun r =>
    (r.lawSubjects gen r.laws).any fun s => s.computes && s.routine.sig.name == f.sig.name
  let computes (r : CheckedRoutine) : List String :=
    if !computing.any (·.sig.name == r.sig.name) then [] else
    [statement s!"`{r.sig.name}` computes what its body says, and satisfies its contract."
      s!"{r.sig.name}.Computes" (r.correct gen (some (r.computed gen))),
     lines (r.prove gen (computes := true)).2]
  let recordObligations := gen.records.map fun rd => (rd, rd.obligations gen)
  let functions := gen.routines.flatMap (fun r => (r.subjects gen ++ r.lawSubjects gen r.laws).map (·.routine.sig.name)) ++
    gen.records.flatMap fun rd => (Ty.record rd.name (rd.types.map .var)).invariantRoutines gen
  let laws (r : CheckedRoutine) : List Obligation := r.laws.map (r.lawObligation gen)
  -- Records go where they were declared, among the routines.
  let code := (List.range (gen.routines.length + 1)).flatMap fun i =>
    (gen.records.filter (·.after == i)).map (lines ·.code) ++ (gen.routines[i]?.map fun r => lines (r.code gen)).toList
  -- Predicates and the validity of records go where they were declared, before routine `i`:
  -- a predicate may be about a record, and an invariant may use predicates and routines.
  let declaredBefore (i : Nat) : List String :=
    let ps := (source.predicates.filter (·.after == i)).map fun p => (p.index, p.lean)
    let vs := (recordObligations.filter (·.1.after == i)).map fun (rd, os) =>
      let theorems := os.toList.map fun (o : Obligation) => statement o.description o.name o.statement
      (rd.index, "\n\n".intercalate (rd.instance gen :: theorems))
    ((ps ++ vs).mergeSort (·.1 ≤ ·.1)).map (·.2)
  let combine (r : CheckedRoutine) (goal how : String) (os : List Obligation) (hs : List (String × String)) : String :=
    let self := s!"{gen.module}.{r.sig.name}"
    s!"theorem {self}.{goal}.proof : {self}.{goal} :=\n  " ++ applied s!"{self}.{how}"
      (os.map (s!"{gen.module}.{·.name}.proof") ++ hs.map fun (_, p) => s!"{gen.module}.{p}.proof") ++ "\n"
  return {
    code := file "The program." ["Leafel.Runtime"] code
    theorems := file "What has to be proved. `Correct` is the goal for each routine, and `Lawful` if it has laws; the rest are steps toward them."
      ([s!"Generated.{gen.module}.Code"] ++ if source.usesLean then [s!"Bridge.{gen.module}"] else []) <|
      source.leanTypes.map (·.lean gen.module) ++ source.bridged.map (·.check gen.module) ++
      (proved.zipIdx.flatMap fun ((r, os, _), i) =>
        declaredBefore i ++
        (if functions.contains r.sig.name then
          [lines #[s!"/-- What `{r.sig.name}` returns, as a function. -/",
            s!"noncomputable abbrev {applied s!"{r.sig.name}.Value" (implicitTypes r.sig.typeNames)} {binders r.sig.params} : {r.sig.result.lean} :=",
            s!"  Leafel.value ({r.sig.run gen})"]] else []) ++
        statement s!"`{r.sig.name}` returns a result, and the result satisfies its contract."
          s!"{r.sig.name}.Correct" (r.correct gen) ::
        (os.map fun o => statement o.description o.name o.statement).toList ++
        (if r.laws.isEmpty then [] else
          [statement s!"The code of `{r.sig.name}` satisfies its laws." s!"{r.sig.name}.Lawful" (r.lawful gen)]) ++
        (laws r).map fun o => statement o.description o.name o.statement) ++
        declaredBefore gen.routines.length
    -- What a routine computes is shown with every branch the path took, needed or not.
    soundness := file "Proofs that the theorems about each routine make its code correct."
      (options := if computing.isEmpty then [] else ["set_option linter.unusedSimpArgs false"])
      [s!"Generated.{gen.module}.Theorems", "Leafel.Soundness"] <| proved.flatMap fun (r, _, p) =>
        lines p :: computes r ++ if r.laws.isEmpty then [] else [lines (r.proveLawful gen)]
    obligations := (proved.map fun (r, os, _) => os ++ (laws r).toArray).toArray.flatten ++
      (recordObligations.map (·.2)).toArray.flatten
    combined := String.join <| proved.flatMap fun (r, os, _) =>
      combine r "Correct" "sound" os.toList (hypotheses r.callees (r.subjects gen)) ::
      (if (computes r).isEmpty then [] else
        [combine r "Computes" "computes" os.toList (hypotheses r.callees (r.subjects gen))]) ++
      if r.laws.isEmpty then [] else
        [combine r "Lawful" "lawful" (laws r) (hypotheses [] (r.lawSubjects gen r.laws))]
    -- A record's theorems are goals themselves: there is nothing to combine them into.
    goals := (gen.routines.flatMap fun r =>
      s!"{r.sig.name}.Correct" :: if r.laws.isEmpty then [] else [s!"{r.sig.name}.Lawful"]) ++
      recordObligations.flatMap fun (_, os) => os.toList.map (·.name)
    fromLean
    bridge := if source.usesLean then some (bridgeFile module fromLean) else none }
end Leafel