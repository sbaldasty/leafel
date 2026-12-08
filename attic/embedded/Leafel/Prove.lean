import Lean

/-! # Discharging proof obligations

Every obligation a `routine` generates goes through `leafel_auto`. The wrappers
below differ only in what they say when it fails. -/

namespace Leafel
open Lean Meta Elab Tactic

-- Lets `x % y < y` be proved for a variable `y`, which `gcd`-like recursion needs.
grind_pattern Nat.mod_lt => x % y

/-- The automation. Make this stronger and the whole language gets nicer.
Lemmas tagged `@[grind]` anywhere in a program are used too. -/
macro "leafel_auto" : tactic => `(tactic| first
  | trivial
  | omega
  | grind [Nat.dvd_refl, Nat.dvd_zero])

/-- A recursive call is elaborated as `(f a ⋯).val`. Show it to the user as
`f a ⋯`, the way they wrote it. -/
private def hideVal (e : Expr) : MetaM Expr := do
  return (← instantiateMVars e).replace fun
    | .app (.app (.app (.const ``Subtype.val _) _) _) call =>
      if call.consumeMData.getAppFn.isFVar && call.consumeMData.isApp then some call else none
    | _ => none

/-- The propositions in scope: preconditions, branch conditions, `have`s. -/
private def knownFacts : MetaM MessageData := do
  let mut facts := #[]
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      if ← isProp decl.type then
        facts := facts.push (indentExpr (← hideVal decl.type))
  if facts.isEmpty then return "\nwith no known facts"
  return "\nknowing:" ++ MessageData.joinSep facts.toList ""

/-- Run the automation. On failure, say which obligation failed and what was known. -/
private def proveOr (what : String) : TacticM Unit := withMainContext do
  let target ← getMainTarget
  try
    evalTactic (← `(tactic| leafel_auto))
  catch _ =>
    throwError "cannot prove {what}:{indentExpr (← hideVal target)}{← knownFacts}"

elab "leafel_requires " f:str : tactic => proveOr s!"precondition of `{f.getString}`"
elab "leafel_ensures " f:str : tactic => proveOr s!"postcondition of `{f.getString}`"
elab "leafel_decreases " f:str : tactic => proveOr s!"that recursion in `{f.getString}` terminates"

end Leafel
