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

/-- What `m` returns is `v`, if it returns `a` and is known to return `v`. -/
theorem computes {m : Run β} {a v : β} (h : Returns m fun r => r = v ∧ Q r) (hm : m = pure a) : a = v := by
  obtain ⟨b, rfl, rfl, -⟩ := h
  exact (Except.ok.inj (Option.some.inj hm)).symm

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

theorem list {xs : List α} {m : List α → Run β} (ha : xs = [] → Returns (m []) Q)
    (hb : ∀ x rest, xs = x :: rest → Returns (m (x :: rest)) Q) : Returns (m xs) Q := by
  cases xs with
  | nil => exact ha rfl
  | cons x rest => exact hb x rest rfl

theorem letValue {v : α} {k : α → Run β} (h : ∀ x, x = v → Returns (k x) Q) : Returns (k v) Q :=
  h v rfl

end Returns

namespace ReturnsBoth
variable {α β : Type} {Q : β → Prop}

theorem ret {a : β} (h : Q a) : ReturnsBoth (pure a) (pure a) Q := ⟨a, rfl, rfl, h⟩

/-- A step that is the same in both. -/
theorem of {m : Run β} (h : Returns m Q) : ReturnsBoth m m Q := by
  obtain ⟨a, rfl, ha⟩ := h
  exact ⟨a, rfl, rfl, ha⟩

theorem bind {m m' : Run α} {k k' : α → Run β} {P : α → Prop}
    (hm : ReturnsBoth m m' P) (hk : ∀ a, P a → ReturnsBoth (k a) (k' a) Q) :
    ReturnsBoth (m >>= k) (m' >>= k') Q := by
  obtain ⟨a, rfl, rfl, ha⟩ := hm
  simpa using hk a ha

theorem last {m m' : Run β} {P : β → Prop} (hm : ReturnsBoth m m' P)
    (hk : ∀ a, P a → ReturnsBoth (pure a) (pure a) Q) : ReturnsBoth m m' Q := by
  obtain ⟨a, rfl, rfl, ha⟩ := hm
  exact hk a ha

/-- For a call to a parameter: the function given, and its pure version. -/
theorem apply {m : Run β} {a : β} (h : m = pure a) : ReturnsBoth m (pure a) fun result => result = a :=
  ⟨a, h, rfl, rfl⟩

theorem bindJoin {m m' : Run α} {k k' : α → Run β}
    (h : ReturnsBoth m m' fun a => ∀ x, x = a → ReturnsBoth (k x) (k' x) Q) :
    ReturnsBoth (m >>= k) (m' >>= k') Q :=
  bind h fun a ha => ha a rfl

theorem lastJoin {m m' : Run β} (h : ReturnsBoth m m' fun a => ∀ x, x = a → ReturnsBoth (pure x) (pure x) Q) :
    ReturnsBoth m m' Q :=
  last h fun a ha => ha a rfl

theorem ite {c : Prop} [Decidable c] {a a' b b' : Run β}
    (ha : c → ReturnsBoth a a' Q) (hb : ¬c → ReturnsBoth b b' Q) :
    ReturnsBoth (if c then a else b) (if c then a' else b') Q := by
  by_cases h : c
  · simpa [h] using ha h
  · simpa [h] using hb h

theorem list {xs : List α} {m m' : List α → Run β} (ha : xs = [] → ReturnsBoth (m []) (m' []) Q)
    (hb : ∀ x rest, xs = x :: rest → ReturnsBoth (m (x :: rest)) (m' (x :: rest)) Q) :
    ReturnsBoth (m xs) (m' xs) Q := by
  cases xs with
  | nil => exact ha rfl
  | cons x rest => exact hb x rest rfl

theorem letValue {v : α} {k k' : α → Run β} (h : ∀ x, x = v → ReturnsBoth (k x) (k' x) Q) :
    ReturnsBoth (k v) (k' v) Q :=
  h v rfl

/-- Two runs that each agree with a third agree with each other. -/
theorem trans {m m' n : Run β} {Q' : β → Prop} (h : ReturnsBoth m n Q) (h' : ReturnsBoth m' n Q') :
    ReturnsBoth m m' Q := by
  obtain ⟨a, rfl, rfl, ha⟩ := h
  obtain ⟨b, rfl, hb, -⟩ := h'
  exact ⟨a, rfl, hb.symm, ha⟩

/-- `trans`, and what the result is: the value of the third run. -/
theorem transValue [Nonempty β] {m m' n : Run β} {Q' : β → Prop} (h : ReturnsBoth m n Q)
    (h' : ReturnsBoth m' n Q') : ReturnsBoth m m' fun a => a = value n ∧ Q a := by
  obtain ⟨a, rfl, rfl, ha⟩ := h
  obtain ⟨b, rfl, hb, -⟩ := h'
  exact ⟨a, rfl, hb.symm, rfl, ha⟩

theorem fst {m m' : Run β} (h : ReturnsBoth m m' Q) : Returns m Q := by
  obtain ⟨a, rfl, -, ha⟩ := h
  exact ⟨a, rfl, ha⟩

theorem snd {m m' : Run β} (h : ReturnsBoth m m' Q) : Returns m' Q := by
  obtain ⟨a, -, rfl, ha⟩ := h
  exact ⟨a, rfl, ha⟩

/-- `fst`, and what the result is: the value of the other run. -/
theorem valueFst [Nonempty β] {m m' : Run β} (h : ReturnsBoth m m' Q) :
    Returns m fun a => a = value m' ∧ Q a := by
  obtain ⟨a, rfl, rfl, ha⟩ := h
  exact ⟨a, rfl, rfl, ha⟩

end ReturnsBoth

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

theorem list {m : List α → Run β} {v : List α → β} (xs : List α) (hn : Yields (m []) (v []))
    (hc : ∀ x rest, Yields (m (x :: rest)) (v (x :: rest))) : Yields (m xs) (v xs) :=
  match xs with
  | [] => hn
  | x :: rest => hc x rest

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

/-- A measure that gets smaller with every call can't get smaller forever. -/
theorem measure_step {m m' k : Nat} (h : m' < m) (hk : m < k + 1) : m' < k := by omega

open Lean Meta Elab Tactic in
/-- Turn the goal `Returns (let x := v; k) Q` into `∀ x, x = v → Returns k Q`, and the same
for `ReturnsBoth`, where both runs begin with the same `let`. -/
elab "returns_let" : tactic => liftMetaTactic fun goal => do
  let target ← instantiateMVars (← goal.getType)
  let letOf (m : Expr) : MetaM (Name × Expr × Expr × Expr) := do
    let .letE x ty v body _ := m.consumeMData | throwError "returns_let: no `let` in{indentExpr m}"
    return (x, ty, v, body)
  match_expr target with
  | Returns β m q =>
    let (x, ty, v, body) ← letOf m
    goal.apply (mkAppN (mkConst ``Returns.letValue) #[ty, β, q, v, .lam x ty body .default])
  | ReturnsBoth β m m' q =>
    let (x, ty, v, body) ← letOf m
    let (x', _, _, body') ← letOf m'
    goal.apply (mkAppN (mkConst ``ReturnsBoth.letValue)
      #[ty, β, q, v, .lam x ty body .default, .lam x' ty body' .default])
  | _ => throwError "returns_let: unexpected goal{indentExpr target}"

open Lean Meta Elab Tactic in
/-- Split the goal `Returns (match xs with | [] => a | x :: rest => b) Q` into
`xs = [] → Returns a Q` and `∀ x rest, xs = x :: rest → Returns b Q`, and the same for
`ReturnsBoth`, where both runs match on the same list. -/
elab "returns_match" : tactic => liftMetaTactic fun goal => do
  let target ← instantiateMVars (← goal.getType)
  let byList (m : Expr) : MetaM (Expr × Expr × Expr) := do
    let some app ← matchMatcherApp? m.consumeMData | throwError "returns_match: no `match` in{indentExpr m}"
    let xs := app.discrs[0]!
    let_expr List α := ← whnf (← inferType xs) | throwError "returns_match: not a list{indentExpr xs}"
    let f ← withLocalDeclD `xs (← inferType xs) fun ys =>
      mkLambdaFVars #[ys] { app with discrs := #[ys] }.toExpr
    return (α, xs, f)
  let reduce (branch : Expr) : MetaM Expr := do
    let .reduced branch ← reduceMatcher? branch.headBeta | throwError "returns_match: stuck{indentExpr branch}"
    return branch.headBeta
  match_expr target with
  | Returns β m q =>
    let (α, xs, f) ← byList m
    let goals ← goal.apply (mkAppN (mkConst ``Returns.list) #[α, β, q, xs, f])
    goals.mapM fun g => do
      let type ← forallTelescope (← instantiateMVars (← g.getType)) fun vars body => do
        let_expr Returns _ branch _ := body | throwError "returns_match: unexpected branch{indentExpr body}"
        mkForallFVars vars (mkApp3 (mkConst ``Returns) β (← reduce branch) q)
      g.replaceTargetDefEq type
  | ReturnsBoth β m m' q =>
    let (α, xs, f) ← byList m
    let (_, _, f') ← byList m'
    let goals ← goal.apply (mkAppN (mkConst ``ReturnsBoth.list) #[α, β, q, xs, f, f'])
    goals.mapM fun g => do
      let type ← forallTelescope (← instantiateMVars (← g.getType)) fun vars body => do
        let_expr ReturnsBoth _ branch branch' _ := body | throwError "returns_match: unexpected branch{indentExpr body}"
        mkForallFVars vars (mkApp4 (mkConst ``ReturnsBoth) β (← reduce branch) (← reduce branch') q)
      g.replaceTargetDefEq type
  | _ => throwError "returns_match: unexpected goal{indentExpr target}"

open Lean Meta Elab Tactic in
/-- Turn the goal `Yields (let x := v; k) b` into `Yields k b`, with `v` in place of `x`. -/
elab "yields_let" : tactic => liftMetaTactic fun goal => do
  let target ← instantiateMVars (← goal.getType)
  let_expr Yields β m b := target | throwError "yields_let: unexpected goal{indentExpr target}"
  let .letE _ _ v body _ := m.consumeMData | throwError "yields_let: no `let` in{indentExpr m}"
  return [← goal.replaceTargetDefEq (mkApp3 (mkConst ``Yields) β (body.instantiate1 v).headBeta b)]

open Lean Meta Elab Tactic in
/-- Split a goal `Yields m v`, where `m` and `v` match on the same list, into one for `[]`
and one for `x :: rest`. -/
elab "yields_match" : tactic => liftMetaTactic fun goal => do
  let target ← instantiateMVars (← goal.getType)
  let_expr Yields β m v := target | throwError "yields_match: unexpected goal{indentExpr target}"
  let some app ← matchMatcherApp? m.consumeMData | throwError "yields_match: no `match` in{indentExpr m}"
  let some app' ← matchMatcherApp? v.consumeMData | throwError "yields_match: no `match` in{indentExpr v}"
  let xs := app.discrs[0]!
  let_expr List α := ← whnf (← inferType xs) | throwError "yields_match: not a list{indentExpr xs}"
  let listTy ← inferType xs
  let byList (app : MatcherApp) : MetaM Expr := withLocalDeclD `xs listTy fun ys =>
    mkLambdaFVars #[ys] { app with discrs := #[ys] }.toExpr
  let goals ← goal.apply (mkAppN (mkConst ``Yields.list) #[α, β, ← byList app, ← byList app', xs])
  goals.mapM fun g => do
    let type ← forallTelescope (← instantiateMVars (← g.getType)) fun vars body => do
      let_expr Yields _ m v := body | throwError "yields_match: unexpected branch{indentExpr body}"
      let .reduced m ← reduceMatcher? m.headBeta | throwError "yields_match: stuck{indentExpr m}"
      let .reduced v ← reduceMatcher? v.headBeta | throwError "yields_match: stuck{indentExpr v}"
      mkForallFVars vars (mkApp3 (mkConst ``Yields) β m.headBeta v.headBeta)
    g.replaceTargetDefEq type

end Leafel
