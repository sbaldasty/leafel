# Leafel

Eiffel-style contracts, proved at compile time by Lean.

```lean
routine safeDiv (x y : Nat) : Nat
  requires y ≠ 0
  ensures result * y ≤ x
  := ...

routine average (total count : Nat) : Nat
  := if count > 0 then safeDiv total count else 0   -- fine: the branch implies count ≠ 0
```

- `requires` is proved at every call site.
- `ensures` is proved once, on each path through the body. Callers may rely on it.
- `decreases` is a `Nat` that must shrink at each recursive call (Eiffel's `variant`).
- If the automation can't prove something, establish it with a `have` in the body.

`lake build` checks the language and `Examples.lean`. `lake test` checks that bad
programs are rejected.

| File | Contents |
| --- | --- |
| `Leafel/Routine.lean` | Syntax of `routine` and its translation to Lean |
| `Leafel/Prove.lean` | Proof automation and error messages |

Not supported yet: loops and mutable state, mutual recursion, lexicographic
variants, recursion inside a lambda passed to e.g. `List.map` (the variant
usually can't be proved there), and contracts on function-valued parameters.
