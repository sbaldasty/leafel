import Lean.Data.Json
import Translator.Generate

/-! The `leafel` command. Run it from the root of a Leafel project. -/

open Leafel System

structure Module where
  name : String
  routines : List CheckedRoutine
  output : Output

def Module.source (m : Module) : String := s!"src/{m.name}.leafel"
def Module.proofs (m : Module) : FilePath := s!"Proofs/{m.name}.lean"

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
    let routines ← parseFile text >>= checkFile
    return { name, routines, output := generate name routines }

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

/-- A routine is verified when its theorems are proved and the routines it calls
are verified. -/
def verifiedRoutines (m : Module) (ts : Array TheoremStatus) : List String :=
  m.routines.foldl (init := []) fun done r =>
    let own := ts.all fun t => t.theorem_.routine != r.sig.name || t.proved
    if own && r.callees.all done.contains then done ++ [r.sig.name] else done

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

def printStatus (ms : List Module) : IO Unit := do
  for m in ms do
    let (ts, errors) ← m.status
    let ts ← m.blame ts
    let verified := verifiedRoutines m ts
    IO.println s!"{m.source}: {verified.length} of {m.routines.length} routines verified"
    for r in m.routines do
      let own := ts.filter (·.theorem_.routine == r.sig.name)
      let mark := if verified.contains r.sig.name then "✓" else "✗"
      IO.println s!"  {mark} {r.sig.name} ({(own.filter (·.proved)).size}/{own.size} theorems)"
      for t in own do
        let o := t.theorem_
        unless t.proved do
          IO.println s!"      {m.source}:{o.pos.line}:{o.pos.col}: {t.status}: {o.description}"
          IO.println s!"        {m.name}.{o.name}"
          for p in t.suspects do IO.println s!"        not automatic: {p.note} at {p.pos.line}:{p.pos.col}"
      for f in r.callees do
        unless verified.contains f do IO.println s!"      relies on `{f}`, which isn't verified"
    for e in errors do IO.println s!"  {m.proofs}:{e.line}:{e.col}: {e.message}"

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
      unless current && (← m.proofs.pathExists) do return entry "stale" []
      build #[s!"Generated.{name}.Soundness"]
      let (ts, errors) ← m.status
      let ts ← m.blame ts
      let verified := verifiedRoutines m ts
      return entry "checked" [
        ("proofErrors", jsonList errors fun e => ("message", .str e.message) :: position ⟨e.line, e.col⟩),
        ("routines", jsonList m.routines fun r =>
          [("name", .str r.sig.name), ("verified", .bool (verified.contains r.sig.name)),
           ("unverifiedCallees", .arr ((r.callees.filter (!verified.contains ·)).map Lean.Json.str).toArray)] ++
          position r.pos),
        ("theorems", jsonList ts.toList fun t =>
          let o := t.theorem_
          [("name", .str s!"{m.name}.{o.name}"), ("routine", .str o.routine), ("kind", .str o.kind.show),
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
    -- Combine the proofs into a proof of `Correct` for each routine.
    let combined := m.routines.map fun r =>
      let own := m.output.obligations.filter (·.routine == r.sig.name)
      let proofs := (own.map (s!"{m.name}.{·.name}.proof")).toList ++
        r.callees.map (s!"{m.name}.{·}.Correct.proof")
      s!"theorem {m.name}.{r.sig.name}.Correct.proof : {m.name}.{r.sig.name}.Correct :=\n  " ++
        " ".intercalate (s!"{m.name}.{r.sig.name}.sound" :: proofs) ++ "\n"
    let names := m.routines.map (s!"{·.sig.name}.Correct")
    let (found, _) ← statuses m
      (s!"import Generated.{m.name}.Soundness\nimport Proofs.{m.name}\n" ++ String.join combined) names.toArray
    for n in names do
      unless found.lookup n == some "proved" do
        fail s!"{m.name}.{n} isn't proved (see `leafel status`)"
    IO.println s!"✓ {m.source}: all {names.length} routines are correct"
  let modules := ms.flatMap fun m =>
    ["Code", "Theorems", "Soundness"].map (s!"Generated.{m.name}.{·}") ++ [s!"Proofs.{m.name}"]
  -- One at a time: leanchecker 4.36 can crash when given several modules.
  for m in modules do
    let out ← lake #["env", "leanchecker", m]
    unless out.exitCode == 0 do
      fail s!"leanchecker failed on {m} (exit code {out.exitCode}):\n{out.stdout}{out.stderr}"
  IO.println "✓ leanchecker accepts the compiled proofs"

def eval (ms : List Module) (name expr : String) : IO UInt32 := do
  let some m := ms.find? (·.name == name) | fail s!"there is no src/{name}.leafel"
  let (core, t) ← orFail "expression" (parseExpr expr >>= checkExpr (m.routines.map (·.sig)))
  build #[s!"Generated.{name}.Code"]
  let out ← runLean "Eval" (generateEval name core t) #["--run"]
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
    | ["prove"] => let ms ← loadModules; gen ms; build #["Generated"]; prove ms; return 0
    | ["status"] => let ms ← loadModules; gen ms; build #["Generated"]; printStatus ms; return 0
    | ["status", "--json"] => printStatusJson; return 0
    | ["verify"] => verify (← loadModules); return 0
    | _ => IO.eprintln usage; return 2
  catch e => IO.eprintln s!"{e}"; return 1
