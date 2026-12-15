import Lean

/-! `#leafel_report A.b A.c` prints, for each theorem statement `A.b`, whether
`A.b.proof` proves it. `#leafel_bridge A.Bridge.f` prints, for each definition that the
source declares `from Lean`, whether there is one, and whether it uses `sorry`. The `leafel`
command runs these and reads the output. -/

namespace Leafel
open Lean Elab Command

private def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

private def statusOf (statement : Name) : CommandElabM String := do
  let some info := (← getEnv).find? (statement ++ `proof) | return "unproved"
  unless info.type == .const statement [] do return "broken"
  if (info.value? (allowOpaque := true)).any (·.hasSyntheticSorry) then return "broken"
  let axioms ← collectAxioms (statement ++ `proof)
  if axioms.contains ``sorryAx then return "unproved"
  if axioms.all standardAxioms.contains then return "proved"
  return "axiom"

elab "#leafel_report " statements:ident* : command => do
  for s in statements do
    IO.println s!"leafel:{s.getId}:{← statusOf s.getId}"

/-- `missing`, `empty` if it is a type that Lean can't show has a value, `sorry` if it or
the instance that says it has a value uses `sorry`, and otherwise `defined`. -/
private def bridgeStatusOf (n : Name) : CommandElabM String := do
  let some info := (← getEnv).find? n | return "missing"
  let mut axioms ← collectAxioms n
  -- A type must have a value, for every choice of its type parameters.
  let nonempty ← liftTermElabM <| Meta.forallTelescopeReducing info.type fun xs body => do
    -- A predicate ends in `Prop`, a type in `Type`.
    unless body.isSort && !body.isProp do return some #[]
    let ty := mkAppN (.const n (info.levelParams.map .param)) xs
    let some inst ← Meta.synthInstance? (mkApp (.const ``Nonempty [← Meta.getLevel ty]) ty) | return none
    return some (← (inst.getUsedConstants.toList.mapM collectAxioms)).toArray.flatten
  let some more := nonempty | return "empty"
  axioms := axioms ++ more
  return if axioms.contains ``sorryAx then "sorry" else "defined"

elab "#leafel_bridge " names:ident* : command => do
  for n in names do
    IO.println s!"leafel:{n.getId}:{← bridgeStatusOf n.getId}"

end Leafel
