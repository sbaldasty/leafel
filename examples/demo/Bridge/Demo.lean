import Generated.Demo.Code

/-! The types, predicates and functions that src/Demo.leafel declares `from Lean`, in the
namespace `Demo.Bridge`. A parameter that is a function comes with its domain, which holds
for the arguments that are valid and meet the function's `requires`. These are `abbrev`s so
that `leafel_auto` sees through them.

A type with type parameters, such as `Bag`, says which of its values are valid
(`Leafel.Valid`), and that all are when all values of those types are (`Leafel.AllValid`).
The `grind` lemma lets `leafel_auto` see what validity means. -/

namespace Demo.Bridge

abbrev Nat : Type := _root_.Nat

abbrev sorted (xs : List Int) : Prop := xs.Pairwise (· ≤ ·)

abbrev monotone (f : Int → Int) (dom : Int → Prop) : Prop :=
  ∀ a b, dom a → dom b → a ≤ b → f a ≤ f b

abbrev gcdOf (a b : Int) : Int := Int.gcd a b

abbrev natAbs (x : Int) : Nat := x.natAbs

abbrev fromNat (n : Nat) : Int := n

/-- Some things, in no particular order. -/
structure Bag (T : Type) where
  contents : List T

instance {T : Type} : Nonempty (Bag T) := ⟨⟨[]⟩⟩

/-- A bag is valid when everything in it is. -/
instance {T : Type} [Leafel.Valid T] : Leafel.Valid (Bag T) := ⟨fun b => ∀ x ∈ b.contents, Leafel.valid x⟩

@[grind =] theorem valid_bag {T : Type} [Leafel.Valid T] (b : Bag T) :
    Leafel.valid b = ∀ x ∈ b.contents, Leafel.valid x := rfl

/-- So every bag is valid when everything is. -/
instance {T : Type} [Leafel.Valid T] [Leafel.AllValid T] : Leafel.AllValid (Bag T) :=
  ⟨fun _ x _ => Leafel.AllValid.all x⟩

abbrev contents {T : Type} (b : Bag T) : List T := b.contents

end Demo.Bridge
