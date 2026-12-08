/-! What generated code needs in order to run. -/

namespace Leafel

/-- The outcome of running a routine whose contracts may not have been proved:
a value, a contract violation (with a message), or no answer because it never
terminates. A verified routine always produces a value. -/
abbrev Run := ExceptT String Option

/-- Test a contract at run time. -/
def check (p : Prop) [Decidable p] (message : String) : Run Unit :=
  if p then pure () else throw message

/-- `x / y`, rounding so that the remainder is never negative. -/
def div (x y : Int) : Run Int := do
  check (y ≠ 0) "division by zero"
  pure (x / y)

/-- The remainder of `x / y`, which is never negative. -/
def mod (x y : Int) : Run Int := do
  check (y ≠ 0) "division by zero"
  pure (x % y)

/-- The value that `m` produces, if it produces one. Contracts and laws use this to
speak of a routine as a function. -/
def value {α : Type} [Inhabited α] (m : Run α) : α :=
  match m.run with
  | some (.ok a) => a
  | _ => default

/-- Print the outcome of a run. The result is the process exit code. -/
def report {α : Type} [Repr α] (r : Run α) : IO UInt32 := do
  match r.run with
  | some (.ok a) => IO.println (repr a); return 0
  | some (.error e) => IO.eprintln s!"contract violation: {e}"; return 1
  | none => IO.eprintln "no result"; return 1

end Leafel
