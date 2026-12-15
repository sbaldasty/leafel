import Generated.Demo.Code

/-! The types, predicates and functions that src/Demo.leafel declares `from Lean`, in the
namespace `Demo.Bridge`. A parameter that is a function comes with its domain, which holds
for the arguments that are valid and meet the function's `requires`. These are `abbrev`s so
that `leafel_auto` sees through them. -/

namespace Demo.Bridge

abbrev Nat : Type := _root_.Nat

abbrev sorted (xs : List Int) : Prop := xs.Pairwise (· ≤ ·)

abbrev monotone (f : Int → Int) (dom : Int → Prop) : Prop :=
  ∀ a b, dom a → dom b → a ≤ b → f a ≤ f b

abbrev gcdOf (a b : Int) : Int := Int.gcd a b

abbrev natAbs (x : Int) : Nat := x.natAbs

abbrev fromNat (n : Nat) : Int := n

end Demo.Bridge
