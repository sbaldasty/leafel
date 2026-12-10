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
  /-- A routine as a function, which may be generic. -/
  | fn (x : String) (types : List String) (t : Ty)
  | var (x : String) (t : Ty)
  | fact (name : String) (prop : String)
  /-- That `x` is valid. Theorems that people prove leave this out unless `shown`: they
  don't need it where they know what `x` is. -/
  | validity (x name : String) (prop : Pure) (shown : Bool := true)
  /-- `h` defines a variable, as in `x = e`. Only a proof of what a routine computes needs to
  know: it replaces the variable with its definition. -/
  | defines (h : String)
  /-- A rule that tells which way the code went, for `simp` in a proof of what a routine
  computes, such as `ite_eq_left h`. -/
  | rule (r : String)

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
  | .type x | .fn x .. | .var x _ | .fact x _ | .validity _ x .. | .defines x | .rule x => x

/-- Is this in the theorems that people prove? -/
def Known.shown : Known → Bool
  | .validity _ _ _ shown => shown
  | .defines _ | .rule _ => false
  | _ => true

/-- What is known, as the premises of a theorem. -/
def premises (known : List Known) : List String :=
  let rec go (names : List String) : List Known → List String
    | .var x t :: .var y t' :: rest =>
      if t == t' then go (names ++ [x]) (.var y t' :: rest) else binder (names ++ [x]) t :: go [] (.var y t' :: rest)
    | .var x t :: rest => binder (names ++ [x]) t :: go [] rest
    | .type x :: rest => s!"∀ {typeBinder [x]}," :: go [] rest
    | .fn x [] t :: rest => go names (.var x t :: rest)
    | .fn x types t :: rest => s!"∀ {x} : {" → ".intercalate (implicitTypes types ++ [t.lean])}," :: go [] rest
    | .fact _ p :: rest => s!"{p} →" :: go [] rest
    | .validity _ _ p _ :: rest => s!"{p.prop 26} →" :: go [] rest
    | _ :: rest => go [] rest
    | [] => []
  go [] (known.filter (·.shown))
where binder (xs : List String) (t : Ty) : String := s!"∀ {" ".intercalate xs} : {t.lean},"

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
