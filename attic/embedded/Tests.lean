import Examples

/-! Mostly programs that must be rejected, with the errors they produce. -/

-- The postcondition fails on one path, and the error names that path.
/--
error: cannot prove postcondition of `badAbs`:
  x ≥ 0
knowing:
  x < 0
-/
#guard_msgs (error, drop warning) in
routine badAbs (x : Int) : Int
  ensures result ≥ 0
  := if x < 0 then x else x

-- An unguarded call.
/--
error: could not synthesize default value for parameter 'pre1' using tactics
---
error: cannot prove precondition of `safeDiv`:
  count ≠ 0
with no known facts
-/
#guard_msgs (error, drop warning) in
routine badAverage (total count : Nat) : Nat
  := safeDiv total count

-- Preconditions are checked in ordinary Lean code too.
/--
error: could not synthesize default value for parameter 'pre1' using tactics
---
error: cannot prove precondition of `safeDiv`:
  0 ≠ 0
with no known facts
-/
#guard_msgs (error, drop warning) in
example : Nat := safeDiv 10 0

example : Nat := safeDiv 10 2

-- Callers see the contract, not the body: `weak` promises less than it does.
routine weak (x : Int) : Int
  ensures result ≥ 0
  := abs x

-- So this is true, but doesn't follow from `weak`'s contract.
/--
error: cannot prove postcondition of `usesWeak`:
  weak x = x
knowing:
  x > 0
-/
#guard_msgs (error, drop warning) in
routine usesWeak (x : Int) : Int
  requires x > 0
  ensures result = x
  := weak x

-- Without a termination check, this would "prove" anything.
/--
error: could not synthesize default value for parameter 'smaller' using tactics
---
error: cannot prove that recursion in `forever` terminates:
  n + 1 < n
with no known facts
-/
#guard_msgs (error, drop warning) in
routine forever (n : Nat) : Nat
  ensures result = 0
  decreases n
  := forever (n + 1)

-- A recursive call must meet the precondition as well: `n` could be 1.
/--
error: could not synthesize default value for parameter 'pre1' using tactics
---
error: cannot prove precondition of `countdown`:
  n - 2 ≥ 0
knowing:
  n ≥ 0
  ¬n = 0
-/
#guard_msgs (error, drop warning) in
routine countdown (n : Int) : Int
  requires n ≥ 0
  ensures result = 0
  decreases n.toNat
  := if n = 0 then 0 else countdown (n - 2)

-- Recursion needs a variant.
/--
error: `noVariant` is recursive, so it needs a `decreases` clause
-/
#guard_msgs (error, drop warning) in
routine noVariant (n : Nat) : Nat
  := if n = 0 then 0 else noVariant (n - 1)

/-- info: 'mccarthy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mccarthy  -- Lean's standard axioms, and no `sorryAx`
