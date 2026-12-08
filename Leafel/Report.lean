import Lean

/-! `#leafel_report A.b A.c` prints, for each theorem statement `A.b`, whether
`A.b.proof` proves it. The `leafel` command runs this and reads the output. -/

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

end Leafel
