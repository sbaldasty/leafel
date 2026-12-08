import Leafel

/-! Every contract here is proved when this file compiles. -/

/-- Each branch is checked against the contract separately. -/
routine abs (x : Int) : Int
  ensures result ≥ 0
  ensures result = x ∨ result = -x
  := if x < 0 then -x else x

/-- A caller knows only `abs`'s contract, and that is enough here. -/
routine distance (x y : Int) : Int
  ensures result ≥ 0
  ensures x = y → result = 0
  := abs (x - y)

/-- Plain `x / 0` is `0` in Lean. This version rules it out. -/
routine safeDiv (x y : Nat) : Nat
  requires y ≠ 0
  ensures result * y ≤ x
  := have : x / y * y ≤ x := Nat.div_mul_le_self x y
     x / y

/-- The call is accepted because the branch condition implies `count ≠ 0`. -/
routine average (total count : Nat) : Nat
  := if count > 0 then safeDiv total count else 0

/-- The body may rely on its own contract at recursive calls. -/
routine sumTo (n : Nat) : Nat
  ensures 2 * result = n * (n + 1)
  decreases n
  := match n with
     | 0 => 0
     | k + 1 => (k + 1) + sumTo k

/-- McCarthy's 91 function. The outer call terminates only because of what the
contract says about the inner one. -/
routine mccarthy (n : Int) : Int
  ensures n ≤ 100 → result = 91
  ensures n > 100 → result = n - 10
  decreases (101 - n).toNat
  := if n > 100 then n - 10 else mccarthy (mccarthy (n + 11))

/-- When the automation needs help, prove a fact with `have`. -/
routine gcd (a b : Nat) : Nat
  requires a > 0 ∨ b > 0
  ensures result > 0
  ensures result ∣ a
  ensures result ∣ b
  decreases b
  := if b = 0 then a
     else
       let g := gcd b (a % b)
       have : g ∣ a := (Nat.dvd_mod_iff (show g ∣ b by grind)).mp (by grind)
       g

/-- Contracts can describe data structures, and routines can be generic. -/
routine largest (xs : List Int) : Int
  requires xs ≠ []
  ensures result ∈ xs
  ensures ∀ x ∈ xs, x ≤ result
  decreases xs.length
  := match xs with
     | [x] => x
     | x :: y :: rest =>
       let m := largest (y :: rest)
       if x ≤ m then m else x

/-- The index needs no run-time bounds check. -/
routine lookup {α : Type} (xs : Array α) (i : Nat) : α
  requires i < xs.size
  ensures result ∈ xs
  := xs[i]

#eval distance 3 10          -- 7
#eval sumTo 100              -- 5050
#eval mccarthy 5             -- 91
#eval gcd 48 36              -- 12
#eval largest [3, 9, 2]      -- 9
#eval lookup #["a", "b"] 1   -- "b"
