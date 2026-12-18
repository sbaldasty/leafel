import Generated.Bridged.Code

/-! The predicates and functions that src/Bridged.leafel declares `from Lean`. These are
abbreviations, so that the automation sees through them. -/

namespace Bridged.Bridge

abbrev twice (x : Int) : Int := 2 * x

abbrev applyTwice (f : Int → Int) (_ : Int → Prop) (x : Int) : Int := f (f x)

abbrev monotone (f : Int → Int) (dom : Int → Prop) : Prop :=
  ∀ a b, dom a → dom b → a ≤ b → f a ≤ f b

abbrev nonnegative {T : Type} (f : T → Int) (dom : T → Prop) : Prop := ∀ x, dom x → f x ≥ 0

abbrev fixes {T : Type} (f : T → T) (dom : T → Prop) (x : T) : Prop := dom x → f x = x

abbrev permutation {T : Type} (xs ys : List T) : Prop := xs.Perm ys

abbrev ascending (xs : List Int) : Prop := xs.Pairwise (· ≤ ·)

end Bridged.Bridge

namespace Bridged.Bridge

abbrev Nat : Type := _root_.Nat

abbrev Bag (T : Type) : Type := List T

abbrev toNat (x : Int) : Nat := x.toNat

abbrev fromNat (n : Nat) : Int := n

abbrev bagOf {T : Type} (xs : List T) : Bag T := xs

abbrev sameBag {T : Type} (a b : Bag T) : Prop := a.Perm b

abbrev items {T : Type} (b : Bag T) : List T := b

end Bridged.Bridge

namespace Bridged.Bridge

abbrev narrow (x : Int) : Span := ⟨x, x⟩

abbrev broken (x : Int) : Span := ⟨x + 1, x⟩

end Bridged.Bridge
