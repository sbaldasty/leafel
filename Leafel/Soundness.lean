import Lean
import Leafel.Runtime

/-! Lemmas that the generated `Soundness` files use to get from the individual
theorems about a routine to the correctness of its actual code. -/

namespace Leafel

/-- `m` produces a value, and the value satisfies `Q`. -/
abbrev Returns {α : Type} (m : Run α) (Q : α → Prop) : Prop :=
  ∃ result, m = pure result ∧ Q result

namespace Returns
variable {α β : Type} {Q : β → Prop}

theorem ret {a : β} (h : Q a) : Returns (pure a) Q := ⟨a, rfl, h⟩

theorem bind {m : Run α} {k : α → Run β} {P : α → Prop}
    (hm : Returns m P) (hk : ∀ a, P a → Returns (k a) Q) : Returns (m >>= k) Q := by
  obtain ⟨a, rfl, ha⟩ := hm
  simpa using hk a ha

theorem imp {m : Run β} {P : β → Prop} (hm : Returns m P) (h : ∀ a, P a → Q a) : Returns m Q := by
  obtain ⟨a, rfl, ha⟩ := hm
  exact ret (h a ha)

/-- For a branch in the middle of an expression: each path through `m` carries
on into `k` separately. -/
theorem join {m : Run α} {k : α → Run β}
    (h : Returns m fun a => ∀ x, x = a → Returns (k x) Q) : Returns (m >>= k) Q :=
  bind h fun a ha => ha a rfl

theorem check {p : Prop} [Decidable p] {message : String} {k : Unit → Run β}
    (hp : p) (hk : Returns (k ()) Q) : Returns (Leafel.check p message >>= k) Q := by
  simpa [Leafel.check, hp] using hk

theorem ite {c : Prop} [Decidable c] {a b : Run β}
    (ha : c → Returns a Q) (hb : ¬c → Returns b Q) : Returns (if c then a else b) Q := by
  by_cases h : c
  · simpa [h] using ha h
  · simpa [h] using hb h

theorem list {xs : List α} {m : List α → Run β} (ha : xs = [] → Returns (m []) Q)
    (hb : ∀ x rest, xs = x :: rest → Returns (m (x :: rest)) Q) : Returns (m xs) Q := by
  cases xs with
  | nil => exact ha rfl
  | cons x rest => exact hb x rest rfl

theorem letValue {v : α} {k : α → Run β} (h : ∀ x, x = v → Returns (k x) Q) : Returns (k v) Q :=
  h v rfl

end Returns

theorem div_returns {x y : Int} (h : y ≠ 0) : Returns (div x y) fun r => r = x / y :=
  Returns.check h (Returns.ret rfl)

theorem mod_returns {x y : Int} (h : y ≠ 0) : Returns (mod x y) fun r => r = x % y :=
  Returns.check h (Returns.ret rfl)

/-- A variant `m` that is nonnegative whenever it has to shrink can't shrink forever. -/
theorem variant_step {m m' : Int} {k : Nat} (h : 0 ≤ m ∧ m' < m) (hk : (m + 1).toNat < k + 1) :
    (m' + 1).toNat < k := by omega

open Lean Meta Elab Tactic in
/-- Turn the goal `Returns (let x := v; k) Q` into `∀ x, x = v → Returns k Q`. -/
elab "returns_let" : tactic => liftMetaTactic fun goal => do
  let target ← instantiateMVars (← goal.getType)
  let_expr Returns β m q := target | throwError "returns_let: unexpected goal{indentExpr target}"
  let .letE x ty v body _ := m.consumeMData | throwError "returns_let: no `let` in{indentExpr m}"
  goal.apply (mkAppN (mkConst ``Returns.letValue) #[ty, β, q, v, .lam x ty body .default])

open Lean Meta Elab Tactic in
/-- Split the goal `Returns (match xs with | [] => a | x :: rest => b) Q` into
`xs = [] → Returns a Q` and `∀ x rest, xs = x :: rest → Returns b Q`. -/
elab "returns_match" : tactic => liftMetaTactic fun goal => do
  let target ← instantiateMVars (← goal.getType)
  let_expr Returns β m q := target | throwError "returns_match: unexpected goal{indentExpr target}"
  let some app ← matchMatcherApp? m.consumeMData | throwError "returns_match: no `match` in{indentExpr m}"
  let xs := app.discrs[0]!
  let_expr List α := ← whnf (← inferType xs) | throwError "returns_match: not a list{indentExpr xs}"
  let byList ← withLocalDeclD `xs (← inferType xs) fun ys =>
    mkLambdaFVars #[ys] { app with discrs := #[ys] }.toExpr
  let goals ← goal.apply (mkAppN (mkConst ``Returns.list) #[α, β, q, xs, byList])
  goals.mapM fun g => do
    let type ← forallTelescope (← instantiateMVars (← g.getType)) fun vars body => do
      let_expr Returns _ branch _ := body | throwError "returns_match: unexpected branch{indentExpr body}"
      let .reduced branch ← reduceMatcher? branch.headBeta | throwError "returns_match: stuck{indentExpr branch}"
      mkForallFVars vars (mkApp3 (mkConst ``Returns) β branch.headBeta q)
    g.replaceTargetDefEq type

end Leafel
