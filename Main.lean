import Lean.Data.Json
import Translator.Check
import Translator.Generate

/-! The `leafel` command. Run it from the root of a Leafel project. -/

open Leafel System

structure Module where
  name : String
  routines : List CheckedRoutine
  records : List CheckedRecord
  predicates : List CheckedPredicate
  output : Output

/-- What the generator works from, for this module. -/
def Module.gen (m : Module) : Gen :=
  { module := m.name, records := m.records, routines := m.routines, predicates := m.predicates }

def Module.source (m : Module) : String := s!"src/{m.name}.leafel"
def Module.proofs (m : Module) : FilePath := s!"Proofs/{m.name}.lean"
def Module.bridge (m : Module) : FilePath := s!"Bridge/{m.name}.lean"

def Module.generated (m : Module) : List (FilePath × String) :=
  [("Code", m.output.code), ("Theorems", m.output.theorems), ("Soundness", m.output.soundness)].map
    fun (f, text) => (s!"Generated/{m.name}/{f}.lean", text)

def fail {α : Type} (message : String) : IO α := throw (IO.userError message)

def orFail {α : Type} (file : String) : Except SourceError α → IO α
  | .ok a => pure a
  | .error e => fail s!"{file}:{e.pos.line}:{e.pos.col}: {e.message}"

/-- The names of the modules in `src`. -/
def moduleNames : IO (List String) := do
  unless ← FilePath.isDir "src" do fail "no `src` directory here: run this from the root of a Leafel project"
  let mut names := []
  for f in ← FilePath.readDir "src" do
    if f.path.extension == some "leafel" then names := f.path.fileStem.get! :: names
  for name in names do
    unless name.front.isUpper && name.all Char.isAlphanum do
      fail s!"src/{name}.leafel: a file name must start with a capital letter and contain only letters and digits"
  return names.mergeSort (· ≤ ·)

def loadModule (name : String) : IO (Except SourceError Module) := do
  let text ← IO.FS.readFile s!"src/{name}.leafel"
  return do
    let file ← parseFile text >>= checkFile name
    return { name, routines := file.routines, records := file.records, predicates := file.predicates,
             output := generate name file }

def loadModules : IO (List Module) := do
  (← moduleNames).mapM fun name => do orFail s!"src/{name}.leafel" (← loadModule name)

def upToDate (file : FilePath) (text : String) : IO Bool := do
  if ← file.pathExists then return (← IO.FS.readFile file) == text
  return false

/-- Write the generated files, touching only those that changed. -/
def gen (ms : List Module) : IO Unit := do
  for m in ms do
    IO.FS.createDirAll s!"Generated/{m.name}"
    for (file, text) in m.generated do
      unless ← upToDate file text do
        IO.FS.writeFile file text
        IO.println s!"wrote {file}"
    unless ← m.proofs.pathExists do
      IO.FS.createDirAll "Proofs"
      IO.FS.writeFile m.proofs
        s!"import Generated.{m.name}.Theorems\nimport Leafel.Prove\n\n-- Proofs of the theorems in Generated/{m.name}/Theorems.lean.\n-- This file is yours: `leafel prove` only ever adds to the end of it.\n"
      IO.println s!"wrote {m.proofs}"
    if let some text := m.output.bridge then
      unless ← m.bridge.pathExists do
        IO.FS.createDirAll "Bridge"
        IO.FS.writeFile m.bridge text
        IO.println s!"wrote {m.bridge}: define what {m.source} declares `from Lean` there"
  -- The theorems import the Lean definitions, which Lake has to know how to build.
  if ms.any (·.output.bridge.isSome) then
    let lakefile : FilePath := "lakefile.toml"
    if ← lakefile.pathExists then
      unless ((← IO.FS.readFile lakefile).splitOn "name = \"Bridge\"").length > 1 do
        IO.eprintln "warning: lakefile.toml needs a library for Bridge/:\n\n[[lean_lib]]\nname = \"Bridge\"\nglobs = [\"Bridge.+\"]"

def lake (args : Array String) : IO IO.Process.Output := IO.Process.output { cmd := "lake", args }

def build (targets : Array String) : IO Unit := do
  let out ← lake (#["build"] ++ targets)
  unless out.exitCode == 0 do fail s!"`lake build {" ".intercalate targets.toList}` failed:\n{out.stdout}{out.stderr}"

/-- Run Lean on some text. -/
def runLean (name text : String) (args : Array String := #[]) : IO IO.Process.Output := do
  IO.FS.createDirAll ".lake/leafel"
  let file := s!".lake/leafel/{name}.lean"
  IO.FS.writeFile file text
  lake (#["env", "lean"] ++ args ++ #[file])

/-- Ask Lean for the status of each statement, given some text that may prove them.
The text keeps its line numbers, so errors can be traced back to it. -/
def statuses (m : Module) (text : String) (statements : Array String) :
    IO (List (String × String) × IO.Process.Output) := do
  let names := " ".intercalate (statements.map (s!"{m.name}.{·}")).toList
  let out ← runLean s!"Status{m.name}" s!"import Leafel.Report {text}\n#leafel_report {names}\n"
  let found := (out.stdout.splitOn "\n").filterMap fun line => match line.splitOn ":" with
    | ["leafel", name, status] => some ((name.drop (m.name.length + 1)).toString, status)
    | _ => none
  unless found.length == statements.size do
    fail s!"can't read the proof status of {m.name}:\n{out.stdout}{out.stderr}"
  return (found, out)

/-- What the definitions from Lean are like: those that are missing, are types that Lean
can't show have a value, or are types with type parameters that don't say which values are
valid, which stop the theorems from building; and those that use `sorry`, which stop the
theorems that mention them from being proved. -/
structure BridgeStatus where
  missing : List LeanDecl := []
  empty : List LeanDecl := []
  unvalidated : List LeanDecl := []
  sorried : List LeanDecl := []

/-- The first definition that stops the theorems from building. -/
def BridgeStatus.problem? (b : BridgeStatus) : Option LeanDecl := (b.missing ++ b.empty ++ b.unvalidated).head?

/-- Ask Lean about the definitions in `Bridge/<Module>.lean`. -/
def Module.bridgeStatus (m : Module) : IO BridgeStatus := do
  let decls := m.output.fromLean
  if decls.isEmpty then return {}
  unless ← m.bridge.pathExists do fail s!"{m.bridge} is missing: `leafel gen` starts it"
  build #[s!"Bridge.{m.name}"]
  let names := " ".intercalate (decls.map (s!"{m.name}.Bridge.{·.name}"))
  let out ← runLean s!"Bridge{m.name}" s!"import Bridge.{m.name}\nimport Leafel.Report\n#leafel_bridge {names}\n"
  let found := (out.stdout.splitOn "\n").filterMap fun line => match line.splitOn ":" with
    | ["leafel", name, status] => some ((name.drop (m.name.length + "..Bridge".length)).toString, status)
    | _ => none
  unless found.length == decls.length do
    fail s!"can't read what {m.bridge} defines:\n{out.stdout}{out.stderr}"
  let having (status : String) := decls.filter fun d => found.lookup d.name == some status
  return { missing := having "missing", empty := having "empty", unvalidated := having "unvalidated",
           sorried := having "sorry" }

/-- Why the theorems can't be built, if that is the definitions from Lean. -/
def Module.bridgeProblem (m : Module) (b : BridgeStatus) : Option String :=
  if !b.missing.isEmpty then
    let names := ", ".intercalate (b.missing.map (s!"`{·.name}`"))
    some s!"{m.bridge} doesn't define {names}, which {m.source} declares `from Lean`. Add a definition with the declared type, such as:\n\n{bridgeSection m.name (b.missing.map (·.stub))}"
  else if let some d := b.empty.head? then
    some s!"{m.bridge}: Lean can't find a value of the type `{d.name}`, which it must have. Give it an instance of `Nonempty`."
  else if let some d := b.unvalidated.head? then
    some s!"{m.bridge} doesn't say which values of the type `{d.name}` are valid. Give it instances of `Leafel.Valid` and `Leafel.AllValid`, such as:\n\n{bridgeSection m.name [d.validity]}"
  else none

/-- The note that `status` gives about a definition from Lean that uses `sorry`. -/
def Module.sorryNote (m : Module) (d : LeanDecl) : String :=
  s!"`{d.name}` uses `sorry` in {m.bridge}, so nothing that mentions it is proved"

/-- Check the definitions from Lean, before building the theorems that use them. -/
def checkBridges (ms : List Module) : IO (List (Module × BridgeStatus)) :=
  ms.mapM fun m => do
    let b ← m.bridgeStatus
    if let some problem := m.bridgeProblem b then fail problem
    return (m, b)

/-- An error that Lean found in a proofs file. -/
structure ProofError where
  line : Nat
  /-- Counted from 1, unlike Lean's. -/
  col : Nat
  message : String

structure TheoremStatus where
  theorem_ : Obligation
  status : String
  /-- The paths to blame, if it isn't proved: those the automation can't prove. -/
  suspects : Array Path := #[]

def TheoremStatus.proved (t : TheoremStatus) : Bool := t.status == "proved"

/-- A theorem, and an attempt to prove it automatically. -/
def attempt (name : String) : String :=
  s!"\ntheorem {name}.proof : {name} := by\n  leafel_auto\n"

def Module.header (m : Module) : String := s!"import Generated.{m.name}.Theorems\nimport Leafel.Prove\n"

/-- The status of each theorem, and the errors in the proofs file. Those include
leftover proofs of theorems that no longer exist. -/
def Module.status (m : Module) : IO (Array TheoremStatus × List ProofError) := do
  let os := m.output.obligations
  let (found, out) ← statuses m (← IO.FS.readFile m.proofs) (os.map (·.name))
  let errors := (out.stdout.splitOn "\n").filterMap fun l => match l.splitOn ":" with
    | file :: line :: col :: kind :: message =>
      if file.startsWith ".lake/leafel/" && kind.startsWith " error" then
        let message := (":".intercalate message).trimAscii.toString
        some (ProofError.mk line.toNat! (col.toNat! + 1) message)
      else none
    | _ => none
  return (os.map fun o => { theorem_ := o, status := (found.lookup o.name).getD "unproved" }, errors)

/-- Find the paths to blame for the theorems that aren't proved. -/
def Module.blame (m : Module) (ts : Array TheoremStatus) : IO (Array TheoremStatus) := do
  let name (t : TheoremStatus) (i : Nat) := s!"{t.theorem_.name}.path_{i}"
  let todo := ts.filter (!·.proved) |>.flatMap fun t => t.theorem_.paths.mapIdx fun i p => (name t i, t.theorem_.path p)
  if todo.isEmpty then return ts
  let text := todo.map fun (n, statement) =>
    s!"\ndef {m.name}.{n} : Prop :=\n  {"\n  ".intercalate statement.toList}\n{attempt s!"{m.name}.{n}"}"
  let (found, _) ← statuses m (m.header ++ String.join text.toList) (todo.map (·.1))
  let open_ (t : TheoremStatus) (i : Nat) : Bool := !t.proved && found.lookup (name t i) != some "proved"
  return ts.map fun t =>
    { t with suspects := (t.theorem_.paths.mapIdx fun i p => (open_ t i, p)).filter (·.1) |>.map (·.2) |> distinct }
where
  /-- Several paths can lead to the same place. -/
  distinct (ps : Array Path) : Array Path :=
    ps.foldl (init := #[]) fun out p => if out.any (·.pos == p.pos) then out else out.push p

/-- Something that has theorems of its own: a routine, or a record whose invariant calls
routines that have a `requires`. -/
structure Owner where
  name : String
  pos : Pos
  isRecord : Bool
  /-- How `status` names it: `record R`, `type T` for a variant type, or a routine's name. -/
  label : String
  /-- The routines that it relies on. -/
  reliesOn : List String

/-- The routines, and the records that have theorems, in the order they were declared. -/
def Module.owners (m : Module) : List Owner :=
  let records (i : Nat) := (m.records.filter (·.after == i)).filterMap fun rd =>
    if (rd.obligations m.gen).isEmpty then none
    else some { name := rd.name, pos := rd.pos, isRecord := true, reliesOn := rd.reliesOn m.gen,
                label := s!"{if rd.isVariant then "type" else "record"} {rd.name}" }
  (m.routines.zipIdx.flatMap fun (r, i) => records i ++
    [{ name := r.sig.name, pos := r.pos, isRecord := false, reliesOn := r.reliesOn m.gen, label := r.sig.name }]) ++
  records m.routines.length

/-- A routine or record is verified when its theorems are proved and the routines it relies
on are verified. -/
def verified (m : Module) (ts : Array TheoremStatus) : List String :=
  m.owners.foldl (init := []) fun done o =>
    let own := ts.all fun t => t.theorem_.owner != o.name || t.proved
    if own && o.reliesOn.all done.contains then done ++ [o.name] else done

/-- What `leafel status` reports about a module. -/
structure Report where
  theorems : Array TheoremStatus
  /-- The errors in the proofs file. -/
  errors : List ProofError
  /-- The routines and records that are verified. -/
  verified : List String

/-- Find out what is proved, and what to blame for the rest. -/
def Module.report (m : Module) : IO Report := do
  let (ts, errors) ← m.status
  let ts ← m.blame ts
  return { theorems := ts, errors, verified := verified m ts }

/-- Try the automation on everything that has no proof yet. -/
def prove (ms : List Module) : IO Unit := do
  for m in ms do
    let todo := (← m.status).1.filter (·.status == "unproved") |>.map (s!"{m.name}.{·.theorem_.name}")
    let existing ← IO.FS.readFile m.proofs
    -- A name that is already in the file belongs to a proof someone is working on.
    let todo := todo.filter fun n => (existing.splitOn s!"{n}.proof").length == 1
    if todo.isEmpty then continue
    let short (n : String) := (n.drop (m.name.length + 1)).toString
    let (found, _) ← statuses m (m.header ++ String.join (todo.map attempt).toList) (todo.map short)
    let proved := todo.filter fun n => found.lookup (short n) == some "proved"
    unless proved.isEmpty do
      IO.FS.writeFile m.proofs (existing ++ String.join (proved.map attempt).toList)
    IO.println s!"{m.proofs}: added {proved.size} proof(s); {todo.size - proved.size} left for you"

def printStatus (ms : List (Module × BridgeStatus)) : IO Unit := do
  for (m, bridge) in ms do
    let report ← m.report
    let verified := report.verified
    let (records, routines) := m.owners.partition (·.isRecord)
    let count (os : List Owner) := (os.filter (verified.contains ·.name)).length
    let (types, records) := records.partition (·.label.startsWith "type ")
    let some_ (os : List Owner) (what : String) := if os.isEmpty then "" else s!" and {count os} of {os.length} {what}"
    let records := some_ records "records" ++ some_ types "types"
    IO.println s!"{m.source}: {count routines} of {routines.length} routines{records} verified"
    for d in bridge.sorried do IO.println s!"  {m.source}:{d.pos.line}:{d.pos.col}: {m.sorryNote d}"
    for r in m.owners do
      let own := report.theorems.filter (·.theorem_.owner == r.name)
      let mark := if verified.contains r.name then "✓" else "✗"
      IO.println s!"  {mark} {r.label} ({(own.filter (·.proved)).size}/{own.size} theorems)"
      for t in own do
        let o := t.theorem_
        unless t.proved do
          IO.println s!"      {m.source}:{o.pos.line}:{o.pos.col}: {t.status}: {o.description}"
          IO.println s!"        {m.name}.{o.name}"
          for p in t.suspects do IO.println s!"        not automatic: {p.note} at {p.pos.line}:{p.pos.col}"
      for f in r.reliesOn do
        unless verified.contains f do IO.println s!"      relies on `{f}`, which isn't verified"
    for e in report.errors do IO.println s!"  {m.proofs}:{e.line}:{e.col}: {e.message}"

def jsonList {α : Type} (xs : List α) (f : α → List (String × Lean.Json)) : Lean.Json :=
  .arr (xs.map fun x => .mkObj (f x)).toArray

/-- The status of every source file, for editors. This never changes the project's
files. Lines and columns count from 1, and columns count Unicode code points. -/
def printStatusJson : IO Unit := do
  let position (p : Pos) : List (String × Lean.Json) := [("line", p.line), ("column", p.col)]
  let files ← (← moduleNames).mapM fun name => do
    let entry (state : String) (more : List (String × Lean.Json)) : Lean.Json :=
      .mkObj ([("file", .str s!"src/{name}.leafel"), ("module", .str name), ("state", .str state)] ++ more)
    match ← loadModule name with
    | .error e => return entry "invalid" (("message", .str e.message) :: position e.pos)
    | .ok m =>
      let current ← m.generated.allM fun (f, text) => upToDate f text
      unless current && (← m.proofs.pathExists) && (m.output.bridge.isNone || (← m.bridge.pathExists)) do
        return entry "stale" []
      let bridge ← m.bridgeStatus
      if let some problem := m.bridgeProblem bridge then
        let d := bridge.problem?.get!
        return entry "invalid" (("message", .str problem) :: position d.pos)
      build #[s!"Generated.{name}.Soundness"]
      let report ← m.report
      let verified := report.verified
      let (records, routines) := m.owners.partition (·.isRecord)
      let owner (o : Owner) : List (String × Lean.Json) :=
        [("name", .str o.name), ("verified", .bool (verified.contains o.name)),
         ("unverifiedCallees", .arr ((o.reliesOn.filter (!verified.contains ·)).map Lean.Json.str).toArray)] ++
        position o.pos
      return entry "checked" [
        ("proofErrors", jsonList report.errors fun e => ("message", .str e.message) :: position ⟨e.line, e.col⟩),
        -- What comes from Lean and uses `sorry`.
        ("leanSorry", jsonList bridge.sorried fun d =>
          [("name", .str d.name), ("message", .str (m.sorryNote d))] ++ position d.pos),
        ("routines", jsonList routines owner),
        -- Only the records that have theorems.
        ("records", jsonList records owner),
        ("theorems", jsonList report.theorems.toList fun t =>
          let o := t.theorem_
          [("name", .str s!"{m.name}.{o.name}"), ("owner", .str o.owner), ("kind", .str o.kind.show),
           ("status", .str t.status), ("description", .str o.description),
           ("statement", .str ("\n".intercalate o.statement.toList)),
           ("suspects", jsonList t.suspects.toList fun p => ("note", .str p.note) :: position p.pos)] ++
          position o.pos)]
  IO.println (Lean.Json.arr files.toArray).pretty

/-- Check a project from scratch, the way someone who didn't write it would. -/
def verify (ms : List Module) : IO Unit := do
  for m in ms do
    for (file, text) in m.generated do
      unless ← upToDate file text do
        fail s!"{file} isn't what {m.source} generates"
  IO.println "✓ the generated files match the source"
  build #["Generated", "Proofs"]
  IO.println "✓ Lean accepts every file"
  for m in ms do
    let names := m.output.goals
    let (found, _) ← statuses m
      (s!"import Generated.{m.name}.Soundness\nimport Proofs.{m.name}\n" ++ m.output.combined) names.toArray
    for n in names do
      unless found.lookup n == some "proved" do
        fail s!"{m.name}.{n} isn't proved (see `leafel status`)"
    let records := (m.owners.filter (·.isRecord)).length
    let calls := if records == 0 then "" else
      s!", and the calls in {records} {if records == 1 then "invariant" else "invariants"} are allowed"
    IO.println s!"✓ {m.source}: all {m.routines.length} routines are correct{calls}"
  let modules := ms.flatMap fun m =>
    (if m.output.bridge.isSome then [s!"Bridge.{m.name}"] else []) ++
    ["Code", "Theorems", "Soundness"].map (s!"Generated.{m.name}.{·}") ++ [s!"Proofs.{m.name}"]
  -- One at a time: leanchecker 4.36 can crash when given several modules.
  for m in modules do
    let out ← lake #["env", "leanchecker", m]
    unless out.exitCode == 0 do
      fail s!"leanchecker failed on {m} (exit code {out.exitCode}):\n{out.stdout}{out.stderr}"
  IO.println "✓ leanchecker accepts the compiled proofs"

def eval (ms : List Module) (name expr : String) : IO UInt32 := do
  let some m := ms.find? (·.name == name) | fail s!"there is no src/{name}.leafel"
  let (core, t) ← orFail "expression"
    (parseExpr expr (m.records.map fun r => (r.name, r.types.length)) >>= checkExpr (m.routines.map (·.sig)) m.records)
  build #[s!"Generated.{name}.Code"]
  let out ← runLean "Eval" (generateEval m.gen core t) #["--run"]
  IO.print out.stdout
  IO.eprint out.stderr
  return out.exitCode

def usage : String := "usage: leafel <command>

  gen                   translate src/*.leafel to Lean
  eval <Module> <expr>  evaluate an expression; nothing has to be proved
  prove                 try to prove whatever has no proof yet
  status [--json]       show what is proved and what isn't
  verify                check the generated files and all the proofs"

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["gen"] => gen (← loadModules); return 0
    | ["eval", m, e] => let ms ← loadModules; gen ms; eval ms m e
    | ["prove"] => let ms ← loadModules; gen ms; discard <| checkBridges ms; build #["Generated"]; prove ms; return 0
    | ["status"] =>
      let ms ← loadModules; gen ms
      let bridges ← checkBridges ms
      build #["Generated"]; printStatus bridges; return 0
    | ["status", "--json"] => printStatusJson; return 0
    | ["verify"] => verify (← loadModules); return 0
    | _ => IO.eprintln usage; return 2
  catch e => IO.eprintln s!"{e}"; return 1
