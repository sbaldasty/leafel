import Generated.Calculator.Theorems
import Leafel.Prove

-- Proofs of the theorems in Generated/Calculator/Theorems.lean.
-- This file is yours: `leafel prove` only ever adds to the end of it.

theorem Calculator.eval.terminates.proof : Calculator.eval.terminates := by
  leafel_auto

theorem Calculator.exec.terminates.proof : Calculator.exec.terminates := by
  leafel_auto

theorem Calculator.compile.terminates.proof : Calculator.compile.terminates := by
  leafel_auto

-- By induction on `p`, for every machine.
theorem Calculator.exec.append.proof : Calculator.exec.append := by
  leafel_split
  induction p generalizing m with
  | nil => simp_all [Option.cases']
  | cons i rest ih => cases i <;> simp_all [Option.cases'] <;> (repeat' split) <;> simp_all

-- By induction on `e`, for every machine, using `exec.append`.
theorem Calculator.compile.correct.proof : Calculator.compile.correct := by
  leafel_split
  induction e generalizing m with
  | Num n => simp_all [Option.cases']
  | Var x => simp_all [Option.cases']; split <;> simp_all
  | Bin o l r ihl ihr =>
    simp only [*, Option.cases']
    cases eval m.env l <;> try simp only [*]
    cases eval m.env r <;> try simp only [*]
    split <;> simp_all
  | Let x bound body ihb ihbody =>
    simp only [*, Option.cases']
    cases eval m.env bound with
    | none => rfl
    | some v =>
      simp only [*]
      cases eval (Binding.mk x v :: m.env) body <;> simp only [*]

theorem Calculator.operate.calls_div.nonzero.proof : Calculator.operate.calls_div.nonzero := by
  leafel_auto

theorem Calculator.lookup.terminates.proof : Calculator.lookup.terminates := by
  leafel_auto

theorem Calculator.fold.terminates.proof : Calculator.fold.terminates := by
  leafel_auto

theorem Calculator.build.correct.proof : Calculator.build.correct := by
  leafel_auto

-- By induction on `e`, for every environment.
theorem Calculator.fold.same.proof : Calculator.fold.same := by
  leafel_split
  induction e generalizing env <;> grind
