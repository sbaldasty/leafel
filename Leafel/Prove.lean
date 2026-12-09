import Lean

/-! The proof automation behind `leafel prove`. These are ordinary tactics, so
handwritten proofs can use them too. Nothing here has to be trusted. -/

-- Facts about dividing by a variable, which `grind` doesn't know by itself.
grind_pattern Int.emod_lt_of_pos => a % b
grind_pattern Int.emod_nonneg => a % b
-- A list is empty exactly when its length isn't positive. `grind` knows only that a list of
-- length 0 is empty, and doesn't conclude that the length is 0 from `length xs ≤ 0`.
grind_pattern List.length_pos_iff => l.length

namespace Leafel
open Lean Meta Elab Tactic

/-- Introduce everything. Variables keep the names they have in the theorem. Facts
get no name: refer to one by what it says, as in `‹b ≠ 0›`. -/
private partial def introAll (goal : MVarId) : MetaM MVarId := goal.withContext do
  match (← instantiateMVars (← goal.getType)).consumeMData with
  | .forallE x t _ _ =>
    let x := x.eraseMacroScopes
    let x ← if ← isProp t then mkFreshUserName x else pure x
    introAll (← goal.intro x).2
  | _ => return goal

/-- The goals for each path: `A ∧ B` becomes two goals. -/
private partial def splitPaths (goal : MVarId) : MetaM (List MVarId) := do
  let goal ← introAll goal
  if (← instantiateMVars (← goal.getType)).consumeMData.isAppOfArity ``And 2 then
    return (← (← goal.apply (mkConst ``And.intro)).mapM splitPaths).flatten
  return [goal]

/-- Unfold a theorem's statement and split it into its paths. -/
elab "leafel_split" : tactic => withMainContext do
  let goal ← getMainGoal
  let goal ← match (← goal.getType).getAppFn with
    | .const statement _ =>
      if (← getConstInfo statement).hasValue && (← inferType (mkConst statement)).isProp
      then goal.change (← instantiateValueLevelParams (← getConstInfo statement) []) else pure goal
    | _ => pure goal
  replaceMainGoal (← splitPaths goal)

end Leafel

/-- Prove one goal, or fail. -/
macro "leafel_solve" : tactic => `(tactic| first | trivial | omega | grind [Int.emod_self, Int.zero_emod])

/-- Prove a theorem on every path, or fail. -/
macro "leafel_auto" : tactic => `(tactic| (leafel_split <;> leafel_solve))

/-- Split a theorem into its paths, and leave those that can't be proved automatically.
A proof that begins this way survives changes to the easy paths. -/
macro "leafel_paths" : tactic => `(tactic| (leafel_split <;> try leafel_solve))
