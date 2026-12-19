import Generated.Calculator.Theorems
import Leafel.Prove

-- Proofs of the theorems in Generated/Calculator/Theorems.lean.
-- This file is yours: `leafel prove` only ever adds to the end of it.

theorem Calculator.operate.calls_div.nonzero.proof : Calculator.operate.calls_div.nonzero := by
  leafel_auto

theorem Calculator.lookup.terminates.proof : Calculator.lookup.terminates := by
  leafel_auto

theorem Calculator.eval.terminates.proof : Calculator.eval.terminates := by
  leafel_auto

theorem Calculator.exec.terminates.proof : Calculator.exec.terminates := by
  leafel_auto

theorem Calculator.exec.append.proof : Calculator.exec.append := by
  leafel_auto

theorem Calculator.compile.terminates.proof : Calculator.compile.terminates := by
  leafel_auto

theorem Calculator.compile.correct.proof : Calculator.compile.correct := by
  leafel_auto

theorem Calculator.fold.terminates.proof : Calculator.fold.terminates := by
  leafel_auto

theorem Calculator.fold.same.proof : Calculator.fold.same := by
  leafel_auto

theorem Calculator.build.correct.proof : Calculator.build.correct := by
  leafel_auto
