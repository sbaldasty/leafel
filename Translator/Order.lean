import Translator.Syntax

/-! Declarations can come in any order. This finds an order where each comes after what it
relies on, as close to the source as possible, or the circle that prevents one.

A record or variant type is two steps: its fields or forms, which anything may use, and its
invariants, which make it possible to say which of its values are valid. A routine needs the
second, since it is proved for valid arguments, and so does a quantifier over the type. A
predicate that only takes values apart needs only the first, so a type's invariant can use a
predicate about the type itself, as in a sorted tree. -/

namespace Leafel

/-- A step of checking a file: a whole declaration, but for a record or variant type, either its
fields or forms (`invariant := false`) or then its invariants. -/
structure Step where
  decl : Decl
  invariant : Bool := false
  deriving Inhabited

def Decl.name : Decl → String
  | .routine r => r.name | .predicate p => p.name | .record r => r.name | .variant v => v.name
  | .bridged b => b.name | .leanType t => t.name

def Decl.pos : Decl → Pos
  | .routine r => r.pos | .predicate p => p.pos | .record r => r.pos | .variant v => v.pos
  | .bridged b => b.pos | .leanType t => t.pos

/-- Is this a record or a variant type, which has invariants? -/
def Decl.hasInvariant : Decl → Bool
  | .record _ | .variant _ => true
  | _ => false

/-- The names that a declaration brings in: a variant type's forms too. -/
private def Decl.declares : Decl → List String
  | .variant v => v.name :: v.ctors.map (·.name)
  | d => [d.name]

/-- The names that a type mentions. -/
private partial def Ty.names : Ty → List String
  | .list t => t.names
  | .fn ps r => ps.flatMap names ++ r.names
  | .record r args | .bridged r args => r :: args.flatMap names
  | _ => []

/-- A name that an expression uses, and whether it needs to know which values of a type are
valid, as a quantifier over it does. -/
private abbrev Use := String × Bool

/-- The names that an expression uses, except those that `bound` hides. -/
private partial def Expr.uses (bound : List String) : Expr → List Use
  | .ident _ x => if bound.contains x then [] else [(x, false)]
  | .int .. | .bool .. | .string .. => []
  | .list _ es => es.flatMap (uses bound)
  | .bin _ _ a b => a.uses bound ++ b.uses bound
  | .not _ a | .neg _ a | .field _ a _ => a.uses bound
  | .call _ f args => (if bound.contains f then [] else [(f, false)]) ++ args.flatMap (uses bound)
  | .ite _ c a b => c.uses bound ++ a.uses bound ++ b.uses bound
  | .letIn _ x v body => v.uses bound ++ body.uses (x :: bound)
  | .assert _ _ _ p body => p.uses bound ++ body.uses bound
  | .cases _ xs arms => xs.uses bound ++ arms.flatMap fun a =>
    (if ["nil", "cons", "_"].contains a.ctor then [] else [(a.ctor, false)]) ++ a.body.uses (a.vars ++ bound)
  | .quant _ _ x over body =>
    (match over with | .inl t => t.names.map (·, true) | .inr xs => xs.uses bound) ++ body.uses (x :: bound)
  | .make _ r fields => (r, false) :: fields.flatMap (·.2.2.uses bound)
  | .update _ e fields => e.uses bound ++ fields.flatMap (·.2.2.uses bound)
  | .apply _ f args => f.uses bound ++ args.flatMap (uses bound)

private def typeUses (ts : List Ty) : List Use := ts.flatMap fun t => t.names.map (·, false)

private def clauseUses (bound : List String) (cs : List Clause) : List Use :=
  cs.flatMap fun c => c.expr.uses (bound ++ c.types.map (·.2))

/-- What a step uses, and whether it needs the validity of the types among them. -/
private def Step.uses (s : Step) : List Use × Bool :=
  match s.decl, s.invariant with
  | .routine r, _ =>
    let params := r.params.map (·.2.1)
    (typeUses (r.result :: r.params.map (·.2.2)) ++ clauseUses ("result" :: params) (r.requires ++ r.ensures) ++
      clauseUses [] r.satisfies ++ r.body.uses params, true)
  | .predicate p, _ => (typeUses (p.params.map (·.2.2)) ++ p.body.uses (p.params.map (·.2.1)), false)
  | .bridged b, _ => (typeUses (b.params.map (·.2.2) ++ b.result.toList), false)
  | .leanType _, _ => ([], false)
  | .record r, false => (typeUses (r.fields.map (·.2.2)), false)
  | .record r, true => (typeUses (r.fields.map (·.2.2)) ++ clauseUses (r.fields.map (·.2.1)) r.invariant, true)
  | .variant v, false => (typeUses (v.ctors.flatMap (·.fields.map (·.2.2))), false)
  | .variant v, true =>
    (typeUses (v.ctors.flatMap (·.fields.map (·.2.2))) ++
      v.ctors.flatMap (fun c => clauseUses (c.fields.map (·.2.1)) c.invariant), true)

/-- Put the declarations in an order where each step comes after those it relies on, keeping
the order of the source where it can. A name declared twice leaves the order as it is, for
the checker to report. -/
def orderDecls (ds : List Decl) : Except SourceError (List Step) := do
  let ds := ds.toArray
  let steps : Array (Nat × Bool) := ds.zipIdx.flatMap fun (d, i) =>
    if d.hasInvariant then #[(i, false), (i, true)] else #[(i, false)]
  let declared := ds.zipIdx.toList.flatMap fun (d, i) => d.declares.map (·, i)
  let names := declared.map (·.1)
  let toSteps (order : Array (Nat × Bool)) := order.toList.map fun (i, inv) => ({ decl := ds[i]!, invariant := inv } : Step)
  if names.eraseDups.length != names.length then return toSteps steps
  -- What each step relies on. A routine or a quantifier relies on the invariants of a type,
  -- anything else on its forms.
  let deps (step : Nat × Bool) : List (Nat × Bool) :=
    let (i, inv) := step
    let (uses, needsValid) := ({ decl := ds[i]!, invariant := inv } : Step).uses
    let own := if inv then [(i, false)] else []
    own ++ (uses.filterMap fun (x, valid) => do
      let j ← declared.lookup x
      let d := ds[j]!
      -- A routine may call itself, and a type may contain itself.
      guard (j != i)
      return (j, d.hasInvariant && (needsValid || valid))).eraseDups
  let mut placed : Array (Nat × Bool) := #[]
  let mut left := steps
  while !left.isEmpty do
    let ready := left.filter fun s => (deps s).all placed.contains
    let some next := ready[0]? | throw (circle ds deps placed left)
    placed := placed.push next
    left := left.filter (· != next)
  return toSteps placed
where
  /-- The error for a circle among the steps that are `left`. -/
  circle (ds : Array Decl) (deps : Nat × Bool → List (Nat × Bool)) (placed left : Array (Nat × Bool)) : SourceError :=
    let next (s : Nat × Bool) : Nat × Bool := ((deps s).find? (!placed.contains ·)).getD s
    -- Following what each relies on must come back to one of them.
    let start := (List.range left.size).foldl (init := left[0]!) fun s _ => next s
    let path := (List.range left.size).foldl (init := [start]) fun p _ =>
      let n := next p.getLast!
      if p.contains n then p else p ++ [n]
    let named (s : Nat × Bool) : String :=
      if s.2 then s!"the invariant of `{ds[s.1]!.name}`" else s!"`{ds[s.1]!.name}`"
    let chain := match path ++ [start] with
      | a :: rest => s!"{named a} uses {", which uses ".intercalate (rest.map named)}"
      | [] => ""
    let hint := if path.any (·.2) && path.any (ds[·.1]! matches .routine _) then
      ": a routine is proved for valid arguments, so an invariant can't call one that takes its type, but it can use a predicate"
      else if path.all (ds[·.1]! matches .routine _) then ": routines can't call each other in a circle, though one can call itself"
      else if path.all (ds[·.1]! matches .predicate _) then ": predicates can't use each other in a circle, though one can use itself"
      else ": none of them can come first"
    ⟨ds[start.1]!.pos, s!"{chain}{hint}"⟩

end Leafel
