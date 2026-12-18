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

/-! ## Functions as values

A function that is a value, such as the argument of a routine, is its code, wrapped in
`Fn1`, `Fn2`, ... by how many arguments it takes. Code and theorems see the same value. In
theorems, `f x` is what the code returns, as `value` has it. -/

open Lean in
/-- Declare `Fn{n}`, a function of `n` arguments as a value, with what theorems need of it. -/
local macro "leafel_fn" n:num : command => do
  let n := n.getNat
  let fn := mkIdent (.mkSimple s!"Fn{n}")
  let apply := mkIdent (.str (.mkSimple s!"Fn{n}") "apply")
  let as : Array Ident := (Array.range n).map fun i => mkIdent (.mkSimple s!"α{i + 1}")
  let xs : Array Ident := (Array.range n).map fun i => mkIdent (.mkSimple s!"x{i + 1}")
  let β := mkIdent `β
  let ty ← `($fn $as* $β)
  let runTy ← as.foldrM (fun a acc => `($a → $acc)) (← `(Run $β))
  let pureTy ← as.foldrM (fun a acc => `($a → $acc)) (← `($β))
  let f := mkIdent `f
  let valid ← xs.foldrM (fun x acc => `(∀ $x:ident, valid $x → $acc))
    (← `(∃ r, ($f).run $xs* = pure r ∧ valid r))
  let vs ← (as.push β).mapM fun a => `(bracketedBinder| [Valid $a])
  let explicit ← (as.push β).mapM fun a => `(bracketedBinder| ($a : Type))
  let implicit ← (as.push β).mapM fun a => `(bracketedBinder| {$a : Type})
  let hs : Array Ident := (Array.range n).map fun i => mkIdent (.mkSimple s!"h{i + 1}")
  let hyps ← (xs.zip hs).mapM fun (x, h) => `(bracketedBinder| ($h : valid $x))
  let xsB ← xs.mapM fun x => `(bracketedBinder| {$x})
  let validApply := mkIdent (.str (.mkSimple s!"Fn{n}") "valid_apply")
  let returnsName := mkIdent (.str (.mkSimple s!"Fn{n}") "returns")
  let returnsValid := mkIdent (.str (.mkSimple s!"Fn{n}") "ReturnsValid")
  let ofReturnsValid := mkIdent (.str (.mkSimple s!"Fn{n}") "valid_of")
  let hxs ← (xs.zip hs).foldlM (fun acc (x, h) => return acc.push x |>.push h) (#[] : Array Ident)
  let hf := mkIdent `hf
  let cmds ← #[
    `(/-- A function as a value: the code that computes it. That its results have a value
      lets theorems say what it returns, even where its code doesn't. -/
      structure $fn $explicit:bracketedBinder* where
        run : $runTy
        nonempty : Nonempty $β := by exact inferInstance),
    `(instance $implicit:bracketedBinder* [Nonempty $β] : Nonempty $ty :=
        ⟨⟨fun $xs:ident* => pure Classical.ofNonempty, inferInstance⟩⟩),
    `(/-- What the function returns, in theorems. -/
      noncomputable def $apply $implicit:bracketedBinder* (f : $ty) : $pureTy :=
        fun $xs:ident* => @value _ f.nonempty (f.run $xs*)),
    `(noncomputable instance $implicit:bracketedBinder* : CoeFun $ty (fun _ => $pureTy) := ⟨$apply⟩),
    `(/-- It returns a valid result for valid arguments. Irreducible, since proofs never need
      to look inside it, and `grind` would. -/
      @[irreducible] def $returnsValid $implicit:bracketedBinder* $vs:bracketedBinder* ($f : $ty) : Prop := $valid),
    `(/-- Valid: it returns a valid result for valid arguments. -/
      instance $implicit:bracketedBinder* $vs:bracketedBinder* : Valid $ty := ⟨$returnsValid⟩),
    `(theorem $ofReturnsValid $implicit:bracketedBinder* $vs:bracketedBinder* {$f : $ty} ($hf : $valid) : valid $f := by
        show $returnsValid $f; unfold $returnsValid:ident; exact $hf),
    `(/-- A call to a valid function value, with valid arguments, returns what the function returns. -/
      theorem $returnsName $implicit:bracketedBinder* $vs:bracketedBinder* {$f : $ty} $xsB:bracketedBinder*
          ($hf : valid $f) $hyps:bracketedBinder* : ∃ r, ($f).run $xs* = pure r ∧ r = $f $xs* ∧ valid r := by
        change $returnsValid $f at $hf:ident; unfold $returnsValid:ident at $hf:ident
        obtain ⟨r, e, hv⟩ := $hf $hxs*
        exact ⟨r, e, by show r = @value _ ($f).nonempty (($f).run $xs*); rw [e]; rfl, hv⟩),
    `(/-- What a valid function value returns for valid arguments is valid. -/
      theorem $validApply $implicit:bracketedBinder* $vs:bracketedBinder* {$f : $ty} $xsB:bracketedBinder*
          ($hf : valid $f) $hyps:bracketedBinder* : valid ($f $xs*) := by
        change $returnsValid $f at $hf:ident; unfold $returnsValid:ident at $hf:ident
        obtain ⟨r, e, hv⟩ := $hf $hxs*
        show valid (@value _ ($f).nonempty (($f).run $xs*)); rw [e]; exact hv)].mapM id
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
