import Lean
import Leafel.Runtime

/-! The proof automation behind `leafel prove`. These are ordinary tactics, so
handwritten proofs can use them too. Nothing here has to be trusted. -/

-- Facts about dividing by a variable, which `grind` doesn't know by itself.
grind_pattern Int.emod_lt_of_pos => a % b
grind_pattern Int.emod_nonneg => a % b
-- A list is empty exactly when its length isn't positive. `grind` knows only that a list of
-- length 0 is empty, and doesn't conclude that the length is 0 from `length xs ≤ 0`.
grind_pattern List.length_pos_iff => l.length
-- Every list has a positive size, as every value of a type that contains itself does
-- (`T.sizeOf'pos`), so that a list made of parts is smaller than the whole.
theorem List.sizeOf'pos {α : Type} [SizeOf α] (xs : List α) : 0 < sizeOf xs := by cases xs <;> simp <;> omega
grind_pattern List.sizeOf'pos => sizeOf xs

namespace Leafel

@[grind .] theorem valid_of_allValid {α : Type} [Valid α] [AllValid α] (x : α) : valid x := AllValid.all x
-- A list is valid when its elements are, and a function when it takes valid arguments to
-- valid results.
@[grind =] theorem valid_list {α : Type} [Valid α] (xs : List α) : valid xs = ∀ x ∈ xs, valid x := rfl
@[grind =] theorem valid_fun {α β : Type} [Valid α] [Valid β] (f : α → β) :
    valid f = ∀ x, valid x → valid (f x) := rfl
-- What a function value returns where it is defined is valid.
grind_pattern Fn1.valid_apply => Fn1.allows f x1, Fn1.apply f x1
grind_pattern Fn2.valid_apply => Fn2.allows f x1 x2, Fn2.apply f x1 x2
grind_pattern Fn3.valid_apply => Fn3.allows f x1 x2 x3, Fn3.apply f x1 x2 x3
grind_pattern Fn4.valid_apply => Fn4.allows f x1 x2 x3 x4, Fn4.apply f x1 x2 x3 x4
grind_pattern Fn5.valid_apply => Fn5.allows f x1 x2 x3 x4 x5, Fn5.apply f x1 x2 x3 x4 x5
grind_pattern Fn6.valid_apply => Fn6.allows f x1 x2 x3 x4 x5 x6, Fn6.apply f x1 x2 x3 x4 x5 x6
grind_pattern Fn7.valid_apply => Fn7.allows f x1 x2 x3 x4 x5 x6 x7, Fn7.apply f x1 x2 x3 x4 x5 x6 x7
grind_pattern Fn8.valid_apply => Fn8.allows f x1 x2 x3 x4 x5 x6 x7 x8, Fn8.apply f x1 x2 x3 x4 x5 x6 x7 x8
-- A function of Lean's, as a value, returns what it does, and is defined where that is valid.
attribute [grind =] Fn1.apply_ofFun Fn1.allows_ofFun
attribute [grind =] Fn2.apply_ofFun Fn2.allows_ofFun
attribute [grind =] Fn3.apply_ofFun Fn3.allows_ofFun
attribute [grind =] Fn4.apply_ofFun Fn4.allows_ofFun
attribute [grind =] Fn5.apply_ofFun Fn5.allows_ofFun
attribute [grind =] Fn6.apply_ofFun Fn6.allows_ofFun
attribute [grind =] Fn7.apply_ofFun Fn7.allows_ofFun
attribute [grind =] Fn8.apply_ofFun Fn8.allows_ofFun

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

/-- Unfold a theorem's statement and split it into its paths. A theorem that a routine
terminates stops at `∃ measure`: once a measure is chosen, split it again. -/
elab "leafel_split" : tactic => withMainContext do
  let goal ← getMainGoal
  let goal ← match (← goal.getType).getAppFn with
    | .const statement _ =>
      if (← getConstInfo statement).hasValue && (← inferType (mkConst statement)).isProp
      then goal.change (← instantiateValueLevelParams (← getConstInfo statement) []) else pure goal
    | _ => pure goal
  -- A measure that was just chosen is a `fun`, applied to arguments.
  let goal ← goal.change (← Core.betaReduce (← instantiateMVars (← goal.getType)))
  replaceMainGoal (← splitPaths goal)

end Leafel

/-- Prove one goal, or fail. Generic facts can be used at many types, each a new instance, so
`grind` may use more than its usual 1000. -/
macro "leafel_solve" : tactic =>
  `(tactic| first | trivial | omega | grind (instances := 2000) [Int.emod_self, Int.zero_emod])

namespace Leafel
open Lean Meta Elab Tactic

/-- The integer literals in `e`. -/
private partial def intLiterals (e : Expr) : StateM (Array Int) Unit := do
  if e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 0).isConstOf ``Int then
    if let .lit (.natVal n) := e.getArg! 1 then
      unless (← get).contains n do modify (·.push n)
    return
  match e with
  | .app f a => intLiterals f; intLiterals a
  | .lam _ t b _ | .forallE _ t b _ => intLiterals t; intLiterals b
  | .letE _ t v b _ => intLiterals t; intLiterals v; intLiterals b
  | .mdata _ b | .proj _ _ b => intLiterals b
  | _ => pure ()

/-- Does the type contain itself, as a tree does? -/
private def isRecursive (t : Expr) : MetaM Bool := do
  let some n := t.getAppFn.constName? | return false
  let some (.inductInfo i) := (← getEnv).find? n | return false
  return i.isRec || i.isNested

/-- Measures worth trying, of type `τ`, for a theorem that says `p` of some measure:
the length of a list argument or the size of an argument of a type that contains itself (as
a tree does), all of those together, an integer argument, or the distance from an integer
argument to a number in `p`. -/
private def guesses (τ p : Expr) : MetaM (Array Term) := forallTelescope τ fun xs _ => do
  let names := (List.range xs.size).toArray.map fun i => mkIdent (.mkSimple s!"x'{i}")
  let mut ints : Array Ident := #[]
  let mut bodies : Array Term := #[]
  for (x, name) in xs.zip names do
    let t ← whnf (← inferType x)
    if t.isConstOf ``Int then ints := ints.push name
    else if t.isAppOfArity ``List 1 then
      bodies := bodies.push (← `(List.length $name))
      -- A list of trees, whose parts are lists of trees too.
      if ← isRecursive (← whnf (t.getArg! 0)) then bodies := bodies.push (← `(sizeOf $name))
    else if ← isRecursive t then bodies := bodies.push (← `(sizeOf $name))
  if bodies.size > 1 then
    bodies := bodies.push (← bodies.pop.foldrM (init := bodies.back!) fun a b => `($a + $b))
  for x in ints do bodies := bodies.push (← `(Int.toNat $x))
  -- A bound in a test, as in `if n > 100`, may be the number itself or the next one.
  let numbers := (intLiterals p |>.run #[]).2.flatMap fun n => #[n, n + 1]
  for n in numbers.toList.eraseDups do
    let n : Term ← if n < 0 then `(-$(Syntax.mkNumLit (toString n.natAbs))) else pure (Syntax.mkNumLit (toString n))
    for x in ints do
      bodies := bodies.push (← `(Int.toNat (($n : Int) - $x)))
      bodies := bodies.push (← `(Int.toNat ($x - ($n : Int))))
  bodies.mapM fun body => `(fun $names* => $body)

/-- Prove `∃ measure, ...` by guessing a measure that gets smaller on every path. -/
elab "leafel_terminates" : tactic => withMainContext do
  let_expr Exists τ p := (← instantiateMVars (← getMainTarget)).consumeMData
    | throwError "leafel_terminates: the goal isn't `∃ measure, ...`"
  for m in ← guesses τ p do
    let saved ← saveState
    try
      evalTactic (← `(tactic| (refine ⟨$m, ?_⟩; leafel_split <;> leafel_solve)))
      return
    catch _ => saved.restore
  throwError "leafel_terminates: no measure I tried gets smaller on every path. \
    Choose one with `leafel_measure fun ... => ...`."

/-- Prove one path of a theorem, or fail. The theorem that a routine terminates is the
only one with `∃ measure`, because Leafel doesn't let anything else be called `measure`. -/
elab "leafel_path" : tactic => withMainContext do
  let measured := match (← instantiateMVars (← getMainTarget)).consumeMData with
    | .app (.app (.const ``Exists _) _) (.lam `measure ..) => true
    | _ => false
  evalTactic (← if measured then `(tactic| leafel_terminates) else `(tactic| leafel_solve))

end Leafel

/-- Prove a theorem on every path, or fail. -/
macro "leafel_auto" : tactic => `(tactic| (leafel_split <;> leafel_path))

/-- Split a theorem into its paths, and leave those that can't be proved automatically.
A proof that begins this way survives changes to the easy paths. -/
macro "leafel_paths" : tactic => `(tactic| (leafel_split <;> try leafel_path))

/-- Prove that a routine terminates, with `measure` as its measure: split the theorem into
its paths, and leave those that can't be proved automatically. -/
macro "leafel_measure " measure:term : tactic =>
  `(tactic| (leafel_split; refine ⟨$measure, ?_⟩; leafel_split <;> try leafel_solve))
