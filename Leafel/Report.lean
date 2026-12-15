import Lean
import Leafel.Runtime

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

/-- Assume an instance of `cls` for each of `xs`, which are types. -/
private def withInstances {α : Type} (cls : Expr → MetaM Expr) (xs : List Expr) (k : TermElabM α) : TermElabM α :=
  match xs with
  | [] => k
  | x :: xs => do Meta.withLocalDeclD `inst (← cls x) fun _ => withInstances cls xs k

/-- `missing`; `empty` if it is a type that Lean can't show has a value; `unvalidated` if it
is a type with type parameters that doesn't say which of its values are valid, or that all
are when all values of those types are; `sorry` if it or one of those instances uses `sorry`;
and otherwise `defined`. -/
private def bridgeStatusOf (n : Name) : CommandElabM String := do
  let some info := (← getEnv).find? n | return "missing"
  let axioms ← collectAxioms n
  let instances ← liftTermElabM <| Meta.forallTelescopeReducing info.type fun xs body => do
    -- A predicate ends in `Prop`, a type in `Type`.
    unless body.isSort && !body.isProp do return (Except.ok #[] : Except String (Array Name))
    let ty := mkAppN (.const n (info.levelParams.map .param)) xs
    let axiomsOf (inst : Expr) := do return (← inst.getUsedConstants.toList.mapM collectAxioms).toArray.flatten
    -- It must have a value, for every choice of its type parameters.
    let some nonempty ← Meta.synthInstance? (mkApp (.const ``Nonempty [← Meta.getLevel ty]) ty)
      | return Except.error "empty"
    if xs.isEmpty then return Except.ok (← axiomsOf nonempty)
    let valid (x : Expr) := pure (mkApp (.const ``Valid []) x)
    withInstances valid xs.toList do
      let some v ← Meta.synthInstance? (← valid ty) | return Except.error "unvalidated"
      let allValid (x : Expr) := do return mkApp2 (.const ``AllValid []) x (← Meta.synthInstance (← valid x))
      withInstances allValid xs.toList do
        let some a ← Meta.synthInstance? (mkApp2 (.const ``AllValid []) ty v) | return Except.error "unvalidated"
        return Except.ok ((← axiomsOf nonempty) ++ (← axiomsOf v) ++ (← axiomsOf a))
  match instances with
  | .error status => return status
  | .ok more => return if (axioms ++ more).contains ``sorryAx then "sorry" else "defined"

elab "#leafel_bridge " names:ident* : command => do
  for n in names do
    IO.println s!"leafel:{n.getId}:{← bridgeStatusOf n.getId}"

end Leafel
