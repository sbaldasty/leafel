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

/-! ## Induction

A law about a routine that calls itself has the routine's body as one equation for each form
of the argument it takes apart, as in `∀ n rest m, exec (Push n :: rest) m = ...`. Proving it
usually takes induction on an argument of that type, for every value of the others. -/

/-- The `cases'` functions that `e` uses, which write a `match` of a contract or law. -/
private def casesFunctions (e : Expr) : Array Name :=
  e.foldConsts #[] fun n out => match n with
    | .str _ "cases'" => if out.contains n then out else out.push n
    | _ => out

/-- Simplify the goal with every fact, and with the `cases'` functions unfolded. -/
private def simpAll : TacticM Unit := withMainContext do
  let mut names := #[``Option.cases', ``List.cases']
  for e in (← getMainTarget) :: (← getLCtx).decls.toList.filterMap (·.map (·.type)) do
    for n in casesFunctions (← instantiateMVars e) do
      unless names.contains n do names := names.push n
  let lemmas ← names.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
  evalTactic (← `(tactic| simp_all [$lemmas,*]))

/-- A value that a `match` in `e` is on, and that isn't a form yet, from the innermost `match`
out: deciding it may decide the `match`es around it. -/
private partial def undecided (e : Expr) : MetaM (Option Expr) := do
  if let some app ← matchMatcherApp? e then
    for d in app.discrs do
      if let some d' ← undecided d then return d'
    for d in app.discrs do
      if !d.hasLooseBVars && !(← isConstructorApp d) then return d
    for a in app.alts do
      if let some d ← undecided a then return d
    return none
  match e with
  | .app f a => match ← undecided f with
    | some d => return d
    | none => undecided a
  | .lam _ t b _ | .forallE _ t b _ => match ← undecided t with
    | some d => return d
    | none => undecided b
  | .letE _ _ v b _ => match ← undecided v with
    | some d => return d
    | none => undecided b
  | .mdata _ b | .proj _ _ b => undecided b
  | _ => return none

/-- Is `t` a type with more than one form? Its forms then decide which equation applies. -/
private def hasForms (t : Expr) : MetaM Bool := do
  let some n := (← whnf t).getAppFn.constName? | return false
  let some (.inductInfo i) := (← getEnv).find? n | return false
  return i.ctors.length > 1

/-- A variable in the goal whose type has more than one form. -/
private def variableWithForms (goal : MVarId) : MetaM (Option Expr) := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  for d in ← getLCtx do
    if d.isImplementationDetail || !target.containsFVar d.fvarId then continue
    if !(← isProp d.type) && (← hasForms d.type) then return d.toExpr
  return none

/-- The goals for each form of `d`. A value that isn't a variable is named first, with an
equation that says what it is. -/
private def casesOn (goal : MVarId) (d : Expr) : MetaM (List MVarId) := do
  if d.isFVar then return (← goal.cases d.fvarId!).toList.map (·.mvarId)
  let (xs, goal) ← goal.generalize #[{ expr := d, xName? := `x, hName? := `h }]
  return (← goal.cases xs[0]!).toList.map (·.mvarId)

/-- Simplify, and split the goal by the forms of what decides it, at most `fuel` deep. -/
private partial def leafelCases (fuel : Nat) : TacticM Unit := do
  try simpAll catch _ => pure ()
  if (← getUnsolvedGoals).isEmpty then return
  let goal ← getMainGoal
  let next ← match ← goal.withContext do undecided (← instantiateMVars (← goal.getType)) with
    | some d => pure (some d)
    | none => variableWithForms goal
  match fuel, next with
  | fuel + 1, some d =>
    let goals ← goal.withContext (casesOn goal d)
    for g in goals do
      setGoals [g]
      leafelCases fuel
    setGoals []
  | _, _ => evalTactic (← `(tactic| leafel_solve))

/-- Prove the goal by simplifying it with every fact, and splitting it by the forms of the
values that decide it, as a `match` on them does; `leafel_solve` proves what is left. -/
elab "leafel_cases" : tactic => leafelCases 8

/-- The types of which some equation among the facts is about a form, as
`∀ n rest m, exec (Push n :: rest) m = ...` is about a list. -/
private def formTypes (goal : MVarId) : MetaM (Array Name) := goal.withContext do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || !(← isProp d.type) then continue
    out ← forallTelescopeReducing d.type fun _ conclusion => do
      let mut out := out
      let some (_, lhs, _) := conclusion.eq? | return out
      for a in lhs.getAppArgs do
        if ← isConstructorApp a then
          if let some n := (← whnf (← inferType a)).getAppFn.constName? then
            unless out.contains n do out := out.push n
      return out
  return out

/-- Is the variable a value, rather than a type, an instance, a function or a fact? -/
private def isValue (d : LocalDecl) : MetaM Bool := do
  if d.isImplementationDetail || (← isProp d.type) then return false
  let t ← whnf d.type
  return !t.isForall && !t.isSort && !(← isClass? t).isSome

/-- Prove the goal by induction on `x`, for every value of the other variables, and
`leafel_solve` or else `leafel_cases` in each case. -/
private def inductionOn (x : LocalDecl) : TacticM Unit := withMainContext do
  let others ← (← getLCtx).decls.toList.filterMapM fun
    | some d => do
      if d.fvarId != x.fvarId && (← isValue d) then return some (mkIdent d.userName) else return none
    | none => return none
  let x := mkIdent x.userName
  if others.isEmpty then evalTactic (← `(tactic| induction $x:ident <;> first | leafel_solve | leafel_cases))
  else evalTactic (← `(tactic| induction $x:ident generalizing $(others.toArray)* <;> first | leafel_solve | leafel_cases))

/-- Prove the goal by induction on a variable of a type that contains itself, which some
equation among the facts takes apart, for every value of the other variables. With a
variable named, by induction on that one. -/
syntax "leafel_induction" (ppSpace ident)? : tactic

elab_rules : tactic
  | `(tactic| leafel_induction $x:ident) => withMainContext do
    inductionOn (← getLocalDeclFromUserName x.getId)
  | `(tactic| leafel_induction) => withMainContext do
    let goal ← getMainGoal
    let types ← formTypes goal
    for d in ← getLCtx do
      unless ← isValue d do continue
      let t ← whnf d.type
      let some n := t.getAppFn.constName? | continue
      unless types.contains n && (t.isAppOfArity ``List 1 || (← isRecursive t)) do continue
      let saved ← saveState
      try
        inductionOn d
        return
      catch _ => saved.restore
    throwError "leafel_induction: no induction I tried proves the goal"

/-- Prove one path of a theorem, or fail. The theorem that a routine terminates is the
only one with `∃ measure`, because Leafel doesn't let anything else be called `measure`. -/
elab "leafel_path" : tactic => withMainContext do
  let measured := match (← instantiateMVars (← getMainTarget)).consumeMData with
    | .app (.app (.const ``Exists _) _) (.lam `measure ..) => true
    | _ => false
  evalTactic (← if measured then `(tactic| leafel_terminates)
    else `(tactic| first | leafel_solve | leafel_induction))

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
