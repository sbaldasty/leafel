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

/-- For the last step, which has nothing after it but `pure`. -/
theorem last {m : Run β} {P : β → Prop} (hm : Returns m P) (hk : ∀ a, P a → Returns (pure a) Q) :
    Returns m Q := by
  obtain ⟨a, rfl, ha⟩ := hm
  exact hk a ha

/-- For a call to a parameter, which is a function that always returns. -/
theorem apply {a : β} : Returns (pure a) fun result => result = a := ret rfl

theorem of_eq {m m' : Run β} (h : m = m') (hm : Returns m' Q) : Returns m Q := h ▸ hm

theorem mono {m : Run β} {P : β → Prop} (h : Returns m P) (hq : ∀ a, P a → Q a) : Returns m Q := by
  obtain ⟨a, e, ha⟩ := h
  exact ⟨a, e, hq a ha⟩

/-- What `m` returns is its value. -/
theorem value [Nonempty β] {m : Run β} (hm : Returns m Q) : Returns m fun a => a = value m ∧ Q a := by
  obtain ⟨a, rfl, ha⟩ := hm
  exact ret ⟨rfl, ha⟩

/-- For a branch in the middle of an expression: each path through `m` carries
on into `k` separately. -/
theorem bindJoin {m : Run α} {k : α → Run β}
    (h : Returns m fun a => ∀ x, x = a → Returns (k x) Q) : Returns (m >>= k) Q :=
  bind h fun a ha => ha a rfl

theorem lastJoin {m : Run β} (h : Returns m fun a => ∀ x, x = a → Returns (pure x) Q) : Returns m Q :=
  last h fun a ha => ha a rfl

theorem check {p : Prop} [Decidable p] {message : String} {k : Unit → Run β}
    (hp : p) (hk : Returns (k ()) Q) : Returns (Leafel.check p message >>= k) Q := by
  simpa [Leafel.check, hp] using hk

theorem ite {c : Prop} [Decidable c] {a b : Run β}
    (ha : c → Returns a Q) (hb : ¬c → Returns b Q) : Returns (if c then a else b) Q := by
  by_cases h : c
  · simpa [h] using ha h
  · simpa [h] using hb h

/-- For a `match` on `xs`: each case knows what `xs` is. -/
theorem split {xs : α} {m : α → Run β} (h : ∀ y, xs = y → Returns (m y) Q) : Returns (m xs) Q :=
  h xs rfl

theorem letValue {v : α} {k : α → Run β} (h : ∀ x, x = v → Returns (k x) Q) : Returns (k v) Q :=
  h v rfl

end Returns

theorem div_returns {x y : Int} (h : y ≠ 0) : Returns (div x y) fun r => r = x / y :=
  Returns.check h (Returns.ret rfl)

theorem mod_returns {x y : Int} (h : y ≠ 0) : Returns (mod x y) fun r => r = x % y :=
  Returns.check h (Returns.ret rfl)

/-- If `m` produces a value at all, it is `v`. -/
def Yields {α : Type} (m : Run α) (v : α) : Prop := ∀ result, m = pure result → result = v

namespace Yields
variable {α β : Type}

theorem value [Nonempty α] {m : Run α} : Yields m (value m) := by
  rintro a rfl; rfl

theorem returns {m : Run α} {v : α} {Q : α → Prop} (h : Yields m v) (hm : Returns m Q) : m = pure v ∧ Q v := by
  obtain ⟨a, ha, hq⟩ := hm
  exact h a ha ▸ ⟨ha, hq⟩

theorem ret {a : α} : Yields (pure a) a := fun _ h => (Except.ok.inj (Option.some.inj h)).symm

/-- A case that was left out produces no value, so any value will do. -/
theorem omitted {message : String} {a : α} : Yields (Leafel.omitted message) a :=
  fun _ h => nomatch Option.some.inj h

theorem of_eq {m m' : Run α} {a : α} (h : m = m') (hm : Yields m' a) : Yields m a := h ▸ hm

theorem bind {m : Run α} {k : α → Run β} {a : α} {b : β} (hm : Yields m a) (hk : Yields (k a) b) :
    Yields (m >>= k) b := by
  intro result h
  match m, hm, h with
  | some (.ok x), hm, h => exact hk result (hm x rfl ▸ h)
  | some (.error _), _, h => exact nomatch Option.some.inj h
  | none, _, h => exact nomatch h

theorem check {p : Prop} [Decidable p] {message : String} {k : Unit → Run β} {b : β}
    (hk : Yields (k ()) b) : Yields (Leafel.check p message >>= k) b :=
  bind (fun _ _ => rfl) hk

theorem div {x y : Int} : Yields (Leafel.div x y) (x / y) := check ret
theorem mod {x y : Int} : Yields (Leafel.mod x y) (x % y) := check ret

theorem ite {c : Prop} [Decidable c] {m n : Run β} {a b : β} (hm : Yields m a) (hn : Yields n b) :
    Yields (if c then m else n) (if c then a else b) := by
  by_cases h : c
  · simpa [h] using hm
  · simpa [h] using hn

/-- For a `match` on `xs`, in the code and in the value. -/
theorem split {m : α → Run β} {v : α → β} (xs : α) (h : ∀ y, Yields (m y) (v y)) : Yields (m xs) (v xs) :=
  h xs

end Yields

/-! What makes values valid. The soundness proofs build validity from these, following the
shape of each value. `P` is always given, as what validity means for the elements. -/

theorem valid_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := by simp

theorem valid_cons {α : Type} {P : α → Prop} {a : α} {as : List α} (ha : P a) (has : ∀ x ∈ as, P x) :
    ∀ x ∈ a :: as, P x := by
  simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨ha, has⟩

theorem valid_append {α : Type} {P : α → Prop} {as bs : List α} (ha : ∀ x ∈ as, P x) (hb : ∀ x ∈ bs, P x) :
    ∀ x ∈ as ++ bs, P x := by
  simp only [List.mem_append]; rintro x (h | h) <;> simp_all

theorem valid_ite {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {a b : α} (ha : P a) (hb : P b) :
    P (if c then a else b) := by
  split <;> assumption

theorem valid_head {α : Type} {P : α → Prop} {xs rest : List α} {x : α} (h : xs = x :: rest)
    (hv : ∀ y ∈ xs, P y) : P x := hv x (h ▸ List.mem_cons_self)

theorem valid_tail {α : Type} {P : α → Prop} {xs rest : List α} {x : α} (h : xs = x :: rest)
    (hv : ∀ y ∈ xs, P y) : ∀ y ∈ rest, P y := fun y hy => hv y (h ▸ List.mem_cons_of_mem x hy)

/-- What is equal to a valid value is valid. -/
theorem valid_eq {α : Type} {P : α → Prop} {x v : α} (h : x = v) (hv : P v) : P x := h ▸ hv

/-- What is equal to a valid value is valid, the other way round: for the parts of a value. -/
theorem valid_of_eq {α : Type} {P : α → Prop} {x v : α} (h : x = v) (hv : P x) : P v := h ▸ hv

/-- A measure that gets smaller with every call can't get smaller forever. -/
theorem measure_step {m m' k : Nat} (h : m' < m) (hk : m < k + 1) : m' < k := by omega

open Lean Meta Elab Tactic in
/-- Turn the goal `Returns (let x := v; k) Q` into `∀ x, x = v → Returns k Q`. -/
elab "returns_let" : tactic => liftMetaTactic fun goal => do
  let target ← instantiateMVars (← goal.getType)
  let letOf (m : Expr) : MetaM (Name × Expr × Expr × Expr) := do
    let .letE x ty v body _ := m.consumeMData | throwError "returns_let: no `let` in{indentExpr m}"
    return (x, ty, v, body)
  match_expr target with
  | Returns β m q =>
    let (x, ty, v, body) ← letOf m
    goal.apply (mkAppN (mkConst ``Returns.letValue) #[ty, β, q, v, .lam x ty body .default])
  | _ => throwError "returns_let: unexpected goal{indentExpr target}"

open Lean Meta in
/-- `fun y => match y with ...`, from a `match` on something else. -/
def matchOn (app : MatcherApp) : MetaM Expr := do
  let xs := app.discrs[0]!
  withLocalDeclD `xs (← inferType xs) fun ys => mkLambdaFVars #[ys] { app with discrs := #[ys] }.toExpr

open Lean Meta in
/-- The value of a `match`, in a case whose form is known. -/
def reduceMatch (tactic : String) (e : Expr) : MetaM Expr := do
  let .reduced e ← reduceMatcher? e.headBeta | throwError "{tactic}: stuck{indentExpr e}"
  return e.headBeta

open Lean Meta in
/-- Split `goal`, which is `∀ y, ...`, into one goal for each form `y` can take, where `y` is
that form, and its parts are reverted: with `eq`, after the hypothesis that follows `y`. -/
def splitForms (goal : MVarId) (eq : Bool) (reduce : Expr → MetaM Expr) : MetaM (List MVarId) := do
  let (y, goal) ← goal.intro `y
  let (h, goal) ← if eq then (fun (h, g) => (some h, g)) <$> goal.intro `h else pure (none, goal)
  let cases ← goal.cases y
  cases.toList.mapM fun c => do
    let g := c.mvarId
    let g ← g.replaceTargetDefEq (← reduce (← instantiateMVars (← g.getType)))
    let hs := match h with
      | some h => match c.subst.get h with | .fvar h => #[h] | _ => #[]
      | none => #[]
    return (← g.revert (c.fields.filterMap (·.fvarId?) ++ hs)).2

open Lean Meta Elab Tactic in
/-- Split the goal `Returns (match xs with ...) Q` into one for each form that `xs` can take,
as in `xs = [] → Returns a Q` and `∀ x rest, xs = x :: rest → Returns b Q`. -/
elab "returns_match" : tactic => liftMetaTactic fun goal => do
  let target ← instantiateMVars (← goal.getType)
  let_expr Returns β m q := target | throwError "returns_match: unexpected goal{indentExpr target}"
  let some app ← matchMatcherApp? m.consumeMData | throwError "returns_match: no `match` in{indentExpr m}"
  let xs := app.discrs[0]!
  let [g] ← goal.apply (mkAppN (mkConst ``Returns.split) #[← inferType xs, β, q, xs, ← matchOn app])
    | throwError "returns_match: unexpected goals"
  splitForms g true fun body => do
    let_expr Returns _ branch _ := body | throwError "returns_match: unexpected branch{indentExpr body}"
    return mkApp3 (mkConst ``Returns) β (← reduceMatch "returns_match" branch) q

open Lean Meta Elab Tactic in
/-- Turn the goal `Yields (let x := v; k) b` into `Yields k b`, with `v` in place of `x`. -/
elab "yields_let" : tactic => liftMetaTactic fun goal => do
  let target ← instantiateMVars (← goal.getType)
  let_expr Yields β m b := target | throwError "yields_let: unexpected goal{indentExpr target}"
  let .letE _ _ v body _ := m.consumeMData | throwError "yields_let: no `let` in{indentExpr m}"
  return [← goal.replaceTargetDefEq (mkApp3 (mkConst ``Yields) β (body.instantiate1 v).headBeta b)]

open Lean Meta Elab Tactic in
/-- Split a goal `Yields m v`, where `m` and `v` match on the same value, into one for each
form that it can take. -/
elab "yields_match" : tactic => liftMetaTactic fun goal => do
  let target ← instantiateMVars (← goal.getType)
  let_expr Yields β m v := target | throwError "yields_match: unexpected goal{indentExpr target}"
  let some app ← matchMatcherApp? m.consumeMData | throwError "yields_match: no `match` in{indentExpr m}"
  let some app' ← matchMatcherApp? v.consumeMData | throwError "yields_match: no `match` in{indentExpr v}"
  let xs := app.discrs[0]!
  let [g] ← goal.apply (mkAppN (mkConst ``Yields.split) #[← inferType xs, β, ← matchOn app, ← matchOn app', xs])
    | throwError "yields_match: unexpected goals"
  splitForms g false fun body => do
    let_expr Yields _ m v := body | throwError "yields_match: unexpected branch{indentExpr body}"
    return mkApp3 (mkConst ``Yields) β (← reduceMatch "yields_match" m) (← reduceMatch "yields_match" v)

end Leafel
