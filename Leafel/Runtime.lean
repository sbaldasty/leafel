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
/-- Leafel's `Option`, a variant type with the forms `None` and `Some`, is Lean's. -/
instance {α : Type} [Valid α] : Valid (Option α) := ⟨fun x => match x with | none => True | some value => valid value⟩

theorem _root_.Option.valid'def {α : Type} [Valid α] (x : Option α) :
    valid x = (match x with | none => True | some value => valid value) := rfl
@[grind =] theorem _root_.Option.valid'None {α : Type} [Valid α] : valid (none : Option α) = True := rfl
@[grind =] theorem _root_.Option.valid'Some {α : Type} [Valid α] (value : α) : valid (some value) = valid value := rfl

/-- A `match` in a contract, law or predicate takes a list apart with this, and a value of
`Option` with the next. Every theorem then has the same function, where it would have a
`match` of its own, and Lean doesn't see that two `match`es agree. `grind` unfolds it. Code
works out only the case it takes. -/
@[macro_inline] def _root_.List.cases' {α : Type} {β : Sort u} (xs : List α) (nil : β) (cons : α → List α → β) : β :=
  match xs with
  | [] => nil
  | x :: rest => cons x rest
attribute [grind =] List.cases'.eq_def
-- Code tests a contract when each case can be tested.
instance {α : Type} {xs : List α} {nil : Prop} {cons : α → List α → Prop} [Decidable nil]
    [∀ x rest, Decidable (cons x rest)] : Decidable (List.cases' xs nil cons) :=
  match xs with
  | [] => inferInstanceAs (Decidable nil)
  | x :: rest => inferInstanceAs (Decidable (cons x rest))

@[macro_inline] def _root_.Option.cases' {α : Type} {β : Sort u} (x : Option α) (None : β) (Some : α → β) : β :=
  match x with
  | none => None
  | some value => Some value
attribute [grind =] Option.cases'.eq_def
instance {α : Type} {x : Option α} {None : Prop} {Some : α → Prop} [Decidable None]
    [∀ value, Decidable (Some value)] : Decidable (Option.cases' x None Some) :=
  match x with
  | none => inferInstanceAs (Decidable None)
  | some value => inferInstanceAs (Decidable (Some value))

/-- Values of `Option` print as Leafel writes them, as in `Some 3`. -/
instance (priority := high) {α : Type} [Repr α] : Repr (Option α) where
  reprPrec
    | none, _ => "None"
    | some value, prec => Repr.addAppParen (Std.Format.group (Std.Format.nest 2 (Std.Format.joinSep [Std.Format.text "Some", reprArg value] Std.Format.line))) prec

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

/-! ## Functions as values

A function that is a value, such as the argument of a routine, is its code, wrapped in
`Fn1`, `Fn2`, ... by how many arguments it takes. Code and theorems see the same value. In
theorems, `f x` is what the code returns, as `value` has it, and `f.allows x` says that the
code returns a valid result. Every function value is valid: where it is defined is up to
`allows`. A function of Lean's, `g`, is the value `Fn1.ofFun g`, which contracts can use. -/

open Lean in
/-- Declare `Fn{n}`, a function of `n` arguments as a value, with what theorems need of it. -/
local macro "leafel_fn" n:num : command => do
  let n := n.getNat
  let fn := mkIdent (.mkSimple s!"Fn{n}")
  let name (s : String) := mkIdent (.str (.mkSimple s!"Fn{n}") s)
  let as : Array Ident := (Array.range n).map fun i => mkIdent (.mkSimple s!"α{i + 1}")
  let xs : Array Ident := (Array.range n).map fun i => mkIdent (.mkSimple s!"x{i + 1}")
  let β := mkIdent `β
  let ty ← `($fn $as* $β)
  let runTy ← as.foldrM (fun a acc => `($a → $acc)) (← `(Run $β))
  let pureTy ← as.foldrM (fun a acc => `($a → $acc)) (← `($β))
  let f := mkIdent `f
  let hf := mkIdent `hf
  let explicit ← (as.push β).mapM fun a => `(bracketedBinder| ($a : Type))
  let implicit ← (as.push β).mapM fun a => `(bracketedBinder| {$a : Type})
  let xsB ← xs.mapM fun x => `(bracketedBinder| {$x})
  let xsE ← (xs.zip as).mapM fun (x, a) => `(bracketedBinder| ($x : $a))
  let cmds ← #[
    `(/-- A function as a value: the code that computes it. That its results have a value
      lets theorems say what it returns, even where its code doesn't. -/
      structure $fn $explicit:bracketedBinder* where
        run : $runTy
        nonempty : Nonempty $β := by exact inferInstance),
    `(instance $implicit:bracketedBinder* [Nonempty $β] : Nonempty $ty :=
        ⟨⟨fun $xs:ident* => pure Classical.ofNonempty, inferInstance⟩⟩),
    `(/-- What the function returns, in theorems. -/
      noncomputable def $(name "apply") $implicit:bracketedBinder* (f : $ty) : $pureTy :=
        fun $xs:ident* => @value _ f.nonempty (f.run $xs*)),
    `(noncomputable instance $implicit:bracketedBinder* : CoeFun $ty (fun _ => $pureTy) := ⟨$(name "apply")⟩),
    `(/-- A function has no text, so `leafel eval` shows only that it is one. -/
      instance $implicit:bracketedBinder* : Repr $ty := ⟨fun _ _ => "<function>"⟩),
    `(instance $implicit:bracketedBinder* : Valid $ty := ⟨fun _ => True⟩),
    `(instance $implicit:bracketedBinder* : AllValid $ty := ⟨fun _ => trivial⟩),
    `(/-- The function is defined at these arguments: its code returns a valid result.
      Irreducible, since proofs never need to look inside it, and `grind` would. -/
      @[irreducible] def $(name "allows") $implicit:bracketedBinder* [Valid $β] ($f : $ty) $xsE:bracketedBinder* : Prop :=
        ∃ r, ($f).run $xs* = pure r ∧ valid r),
    `(theorem $(name "allows_of") $implicit:bracketedBinder* [Valid $β] {$f : $ty} $xsB:bracketedBinder*
          ($hf : ∃ r, ($f).run $xs* = pure r ∧ valid r) : ($f).allows $xs* := by
        unfold $(name "allows"):ident; exact $hf),
    `(/-- A call to a function value where it is defined returns what the function returns. -/
      theorem $(name "returns") $implicit:bracketedBinder* [Valid $β] {$f : $ty} $xsB:bracketedBinder*
          ($hf : ($f).allows $xs*) : ∃ r, ($f).run $xs* = pure r ∧ r = $f $xs* ∧ valid r := by
        unfold $(name "allows"):ident at $hf:ident
        obtain ⟨r, e, hv⟩ := $hf
        exact ⟨r, e, by show r = @value _ ($f).nonempty (($f).run $xs*); rw [e]; rfl, hv⟩),
    `(/-- What a function value returns where it is defined is valid. -/
      theorem $(name "valid_apply") $implicit:bracketedBinder* [Valid $β] {$f : $ty} $xsB:bracketedBinder*
          ($hf : ($f).allows $xs*) : valid ($f $xs*) := by
        unfold $(name "allows"):ident at $hf:ident
        obtain ⟨r, e, hv⟩ := $hf
        show valid (@value _ ($f).nonempty (($f).run $xs*)); rw [e]; exact hv),
    `(/-- A function of Lean's as a value, for contracts: its code returns what it does. -/
      def $(name "ofFun") $implicit:bracketedBinder* [Nonempty $β] (g : $pureTy) : $ty :=
        ⟨fun $xs:ident* => pure (g $xs*), inferInstance⟩),
    `(theorem $(name "apply_ofFun") $implicit:bracketedBinder* [Nonempty $β] (g : $pureTy) $xsE:bracketedBinder* :
          ($(name "ofFun") g) $xs* = g $xs* := rfl),
    `(/-- A function of Lean's is defined wherever its result is valid. -/
      theorem $(name "allows_ofFun") $implicit:bracketedBinder* [Nonempty $β] [Valid $β] (g : $pureTy)
          $xsE:bracketedBinder* : ($(name "ofFun") g).allows $xs* ↔ valid (g $xs*) := by
        unfold $(name "allows"):ident
        exact ⟨fun ⟨_, e, h⟩ => by cases e; exact h, fun h => ⟨_, rfl, h⟩⟩)].mapM id
  return ⟨mkNullNode cmds⟩

leafel_fn 1
leafel_fn 2
leafel_fn 3
leafel_fn 4
leafel_fn 5
leafel_fn 6
leafel_fn 7
leafel_fn 8

/-- Print the outcome of a run. The result is the process exit code. -/
def report {α : Type} [Repr α] (r : Run α) : IO UInt32 := do
  match r.run with
  | some (.ok a) => IO.println (repr a); return 0
  | some (.error e) => IO.eprintln s!"contract violation: {e}"; return 1
  | none => IO.eprintln "no result"; return 1

end Leafel
