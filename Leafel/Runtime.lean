/-! What generated code needs in order to run. -/

namespace Leafel

/-- The outcome of running a routine whose contracts may not have been proved:
a value, no way to go on (with a message), or no answer because it never
terminates. A verified routine always produces a value. -/
abbrev Run := ExceptT String Option

/-- Stop unless `p` holds. Routines don't test their contracts, but division tests its
divisor, and `leafel eval` tests the contracts of the calls it is given. -/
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

/-- A case that was left out of a `match`. -/
def omitted {α : Type} (message : String) : Run α := throw message

/-- Some value of a type, where it doesn't matter which. Every Leafel type has one. -/
noncomputable def arbitrary {α : Type} [Nonempty α] : α := Classical.ofNonempty

/-- What it takes for a value of a type to be one that a program can make: every record in
it satisfies its invariant. Generic routines are proved correct for any choice of this,
so that a type parameter can stand for a record. -/
class Valid (α : Type) where
  valid : α → Prop

export Valid (valid)

instance : Valid Int := ⟨fun _ => True⟩
instance : Valid Bool := ⟨fun _ => True⟩
instance : Valid String := ⟨fun _ => True⟩
instance {α : Type} [Valid α] : Valid (List α) := ⟨fun xs => ∀ x ∈ xs, valid x⟩
/-- A function is valid if it takes valid arguments to valid results. -/
instance {α β : Type} [Valid α] [Valid β] : Valid (α → β) := ⟨fun f => ∀ x, valid x → valid (f x)⟩

/-- Every value of the type is valid: it has no records in it, or it comes from Lean and has
no type parameters. -/
class AllValid (α : Type) [Valid α] : Prop where
  all : ∀ x : α, valid x

instance : AllValid Int := ⟨fun _ => trivial⟩
instance : AllValid Bool := ⟨fun _ => trivial⟩
instance : AllValid String := ⟨fun _ => trivial⟩
instance {α : Type} [Valid α] [AllValid α] : AllValid (List α) := ⟨fun _ x _ => AllValid.all x⟩
instance {α β : Type} [Valid α] [Valid β] [AllValid β] : AllValid (α → β) := ⟨fun f x _ => AllValid.all (f x)⟩

/-- Every value is valid. Facts about a generic routine that hold for this choice hold for
any value at all. -/
@[reducible] def Valid.trivial (α : Type) : Valid α := ⟨fun _ => True⟩

/-- The value that `m` produces, if it produces one. Contracts and laws use this to
speak of a routine as a function. -/
noncomputable def value {α : Type} [Nonempty α] (m : Run α) : α :=
  match m.run with
  | some (.ok a) => a
  | _ => arbitrary

/-- `m` and `m'` produce the same value, and the value satisfies `Q`. A routine that takes
functions is run in step with a copy of itself that is given pure functions instead, which
agree on valid arguments: whatever it is given, it computes the same as its pure version. -/
abbrev ReturnsBoth {α : Type} (m m' : Run α) (Q : α → Prop) : Prop :=
  ∃ result, m = pure result ∧ m' = pure result ∧ Q result

/-- Print the outcome of a run. The result is the process exit code. -/
def report {α : Type} [Repr α] (r : Run α) : IO UInt32 := do
  match r.run with
  | some (.ok a) => IO.println (repr a); return 0
  | some (.error e) => IO.eprintln s!"contract violation: {e}"; return 1
  | none => IO.eprintln "no result"; return 1

end Leafel
