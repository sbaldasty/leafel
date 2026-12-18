import Translator.Generate.Code

/-! What has to be proved (`Obligation`), and what is known at each point of a
routine (`Known`), which becomes the premises of a theorem. -/

namespace Leafel

open Text

inductive Kind where
  | requires | ensures | satisfies | terminates | assert
  deriving BEq

def Kind.show : Kind → String
  | .requires => "requires" | .ensures => "ensures" | .satisfies => "satisfies" | .terminates => "terminates" | .assert => "assert"

/-- One way for a program to reach something that must hold there. -/
structure Path where
  pos : Pos
  /-- What happens at `pos`. -/
  note : String
  premises : List String
  goal : String

/-- Something to prove: that a clause holds on every path that reaches it. There is
one theorem for each clause, so its name doesn't depend on how many paths there are. -/
structure Obligation where
  /-- The routine it is about, or the record. -/
  owner : String
  /-- Name of the statement, without the module. -/
  name : String
  kind : Kind
  pos : Pos
  description : String
  /-- The routine's parameters and `requires`, which every path begins with. -/
  common : List String
  paths : Array Path

/-- What is known at a point in a routine. -/
inductive Known where
  /-- A type parameter, with a meaning for valid values. -/
  | type (x : String)
  /-- A routine as a function, which may be generic. With `value`, it is a value, as it is
  wherever it is an argument; otherwise it is a function of Lean's. -/
  | fn (x : String) (types : List String) (t : Ty) (value : Bool)
  | var (x : String) (t : Ty)
  | fact (name : String) (prop : String)
  /-- That `x` is valid. Theorems that people prove leave this out unless `shown`: they
  don't need it where they know what `x` is. -/
  | validity (x name : String) (prop : Pure) (shown : Bool := true)

/-- Generating theorems, given what they all begin with: the functions, and what is known
about them. -/
abbrev G := ReaderT (List Known) (StateM (Array Obligation × Nat))

/-- A theorem about one path alone. -/
def Obligation.path (o : Obligation) (p : Path) : Array String :=
  (o.common ++ p.premises).toArray.push p.goal

/-- The lines of the theorem. -/
def Obligation.statement (o : Obligation) : Array String :=
  match o.paths.toList with
  | [p] => o.path p
  | ps => o.common.toArray ++ (ps.zipIdx 1).flatMap fun (p, i) =>
    let ls := p.premises ++ [p.goal]
    let close := if i == ps.length then ")" else ") ∧"
    ls.zipIdx.map fun (l, j) =>
      (if j == 0 then "(" else "  ") ++ l ++ (if j + 1 == ls.length then close else "")

/-- `x = p`, as an equation even for `Bool`. -/
def equation (x : String) (p : Pure) : String := s!"{x} = {p.term 51}"

def freshFact (p : String) : G Known := modifyGet fun (os, n) => (.fact s!"h'{n + 1}" p, os, n + 1)

def freshValidity (x : String) (p : Pure) (shown : Bool := true) : G Known :=
  modifyGet fun (os, n) => (.validity x s!"h'{n + 1}" p shown, os, n + 1)

def Known.name : Known → String
  | .type x | .fn x .. | .var x _ | .fact x _ | .validity _ x .. => x

/-- Is this in the theorems that people prove? -/
def Known.shown : Known → Bool
  | .validity _ _ _ shown => shown
  | _ => true

/-- What is known, as the premises of a theorem. -/
def premises (known : List Known) : List String :=
  -- Each is a variable and its type, or a premise. Variables of the same type in a row are
  -- bound together.
  let parts : List (Option (String × String) × String) := (known.filter (·.shown)).map fun
    | .var x t => (some (x, t.lean), "")
    | .fn x [] t value => (some (x, if value then t.lean else t.signatureLean), "")
    | .fn x types t value =>
      let ty := if value then t.lean else t.signatureLean
      (none, s!"∀ {x} : {" → ".intercalate (implicitTypes types ++ [ty])},")
    | .type x => (none, s!"∀ {typeBinder [x]},")
    | .fact _ p => (none, s!"{p} →")
    | .validity _ _ p _ => (none, s!"{p.prop 26} →")
  let rec go (names : List String) : List (Option (String × String) × String) → List String
    | (some (x, t), _) :: (some (y, t'), l) :: rest =>
      if t == t' then go (names ++ [x]) ((some (y, t'), l) :: rest)
      else s!"∀ {" ".intercalate (names ++ [x])} : {t}," :: go [] ((some (y, t'), l) :: rest)
    | (some (x, t), _) :: rest => s!"∀ {" ".intercalate (names ++ [x])} : {t}," :: go [] rest
    | (none, l) :: rest => l :: go [] rest
    | [] => []
  go [] parts

/-- What the soundness proof calls a theorem, and one path of it. -/
def Obligation.hyp (o : Obligation) : String :=
  "o'" ++ (o.name.drop (o.owner.length + 1)).toString.replace "." "'"
def Obligation.pathHyp (o : Obligation) (i : Nat) : String := s!"{o.hyp}'{i}"

namespace Text

def conj (ps : List String) : String :=
  if ps.isEmpty then "True" else " ∧ ".intercalate ps

/-- A proof of `conj`, or a pattern that takes one apart. -/
def tuple : List String → String
  | [] => "⟨⟩"
  | [p] => p
  | ps => s!"⟨{", ".intercalate ps}⟩"

end Text

end Leafel
