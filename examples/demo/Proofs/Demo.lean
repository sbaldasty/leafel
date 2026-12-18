import Generated.Demo.Theorems
import Leafel.Prove

-- Proofs of the theorems in Generated/Demo/Theorems.lean.
-- This file is yours: `leafel prove` only ever adds to the end of it.

theorem Demo.abs.nonnegative.proof : Demo.abs.nonnegative := by
  leafel_auto

theorem Demo.abs.same_size.proof : Demo.abs.same_size := by
  leafel_auto

theorem Demo.distance.nonnegative.proof : Demo.distance.nonnegative := by
  leafel_auto

theorem Demo.distance.zero_if_same.proof : Demo.distance.zero_if_same := by
  leafel_auto

theorem Demo.average.calls_div.nonzero.proof : Demo.average.calls_div.nonzero := by
  leafel_auto

theorem Demo.sumTo.closed_form.proof : Demo.sumTo.closed_form := by
  leafel_auto

theorem Demo.sumTo.calls_sumTo.nonnegative.proof : Demo.sumTo.calls_sumTo.nonnegative := by
  leafel_auto

theorem Demo.sumTo.terminates.proof : Demo.sumTo.terminates := by
  leafel_auto

theorem Demo.mccarthy.small.proof : Demo.mccarthy.small := by
  leafel_auto

theorem Demo.mccarthy.large.proof : Demo.mccarthy.large := by
  leafel_auto

theorem Demo.mccarthy.terminates.proof : Demo.mccarthy.terminates := by
  leafel_auto

theorem Demo.gcd.positive.proof : Demo.gcd.positive := by
  leafel_auto

theorem Demo.gcd.divides_b.proof : Demo.gcd.divides_b := by
  leafel_auto

theorem Demo.gcd.calls_mod.nonzero.proof : Demo.gcd.calls_mod.nonzero := by
  leafel_auto

theorem Demo.gcd.calls_gcd.nonnegative.proof : Demo.gcd.calls_gcd.nonnegative := by
  leafel_auto

theorem Demo.gcd.calls_gcd.not_both_zero.proof : Demo.gcd.calls_gcd.not_both_zero := by
  leafel_auto

theorem Demo.gcd.terminates.proof : Demo.gcd.terminates := by
  leafel_auto

theorem Demo.largest.member.proof : Demo.largest.member := by
  leafel_auto

theorem Demo.largest.upper_bound.proof : Demo.largest.upper_bound := by
  leafel_auto

theorem Demo.largest.calls_largest.nonempty.proof : Demo.largest.calls_largest.nonempty := by
  leafel_auto

theorem Demo.largest.terminates.proof : Demo.largest.terminates := by
  leafel_auto

theorem Demo.nth.member.proof : Demo.nth.member := by
  leafel_auto

theorem Demo.nth.calls_nth.in_range.proof : Demo.nth.calls_nth.in_range := by
  leafel_auto

theorem Demo.nth.terminates.proof : Demo.nth.terminates := by
  leafel_auto

-- By hand: whatever divides both `b` and `a % b` also divides `a`.
theorem Demo.gcd.divides_a.proof : Demo.gcd.divides_a := by
  leafel_paths
  have hb := Int.dvd_of_emod_eq_zero ‹b % r_2 = 0›
  have hr := Int.dvd_of_emod_eq_zero ‹r % r_2 = 0›
  rw [‹r = a % b›] at hr
  apply Int.emod_eq_zero_of_dvd
  rw [← Int.mul_ediv_add_emod a b]
  exact Int.dvd_add (Int.dvd_mul_of_dvd_left hb) hr

theorem Demo.le.reflexive.proof : Demo.le.reflexive := by
  leafel_auto

theorem Demo.le.antisymmetric.proof : Demo.le.antisymmetric := by
  leafel_auto

theorem Demo.le.transitive.proof : Demo.le.transitive := by
  leafel_auto

theorem Demo.lt.transitive.proof : Demo.lt.transitive := by
  leafel_auto

theorem Demo.lt.opposite_of_le.proof : Demo.lt.opposite_of_le := by
  leafel_auto

theorem Demo.le.total.proof : Demo.le.total := by
  leafel_auto

theorem Demo.greatest.member.proof : Demo.greatest.member := by
  leafel_auto

theorem Demo.greatest.upper_bound.proof : Demo.greatest.upper_bound := by
  leafel_auto

theorem Demo.greatest.calls_greatest.nonempty.proof : Demo.greatest.calls_greatest.nonempty := by
  leafel_auto

theorem Demo.greatest.terminates.proof : Demo.greatest.terminates := by
  leafel_auto

theorem Demo.best.member.proof : Demo.best.member := by
  leafel_auto

theorem Demo.best.upper_bound.proof : Demo.best.upper_bound := by
  leafel_auto

theorem Demo.best.calls_best.order.proof : Demo.best.calls_best.order := by
  leafel_auto

theorem Demo.best.calls_best.nonempty.proof : Demo.best.calls_best.nonempty := by
  leafel_auto

theorem Demo.best.terminates.proof : Demo.best.terminates := by
  leafel_auto

theorem Demo.ge.meaning.proof : Demo.ge.meaning := by
  leafel_auto

theorem Demo.ge.transitive.proof : Demo.ge.transitive := by
  leafel_auto

theorem Demo.ge.total.proof : Demo.ge.total := by
  leafel_auto

theorem Demo.smallest.calls_best.order.proof : Demo.smallest.calls_best.order := by
  leafel_auto

theorem Demo.smallest.calls_best.nonempty.proof : Demo.smallest.calls_best.nonempty := by
  leafel_auto

theorem Demo.smallest.lower_bound.proof : Demo.smallest.lower_bound := by
  leafel_auto

theorem Demo.largest.omits.nil.proof : Demo.largest.omits.nil := by
  leafel_auto

theorem Demo.nth.omits.nil.proof : Demo.nth.omits.nil := by
  leafel_auto

theorem Demo.greatest.omits.nil.proof : Demo.greatest.omits.nil := by
  leafel_auto

theorem Demo.best.omits.nil.proof : Demo.best.omits.nil := by
  leafel_auto

theorem Demo.smallest.single.proof : Demo.smallest.single := by
  leafel_auto

theorem Demo.widen.makes_Range.ordered.proof : Demo.widen.makes_Range.ordered := by
  leafel_auto

theorem Demo.widen.contains.proof : Demo.widen.contains := by
  leafel_auto

theorem Demo.width.calls_nth.in_range.proof : Demo.width.calls_nth.in_range := by
  leafel_auto

theorem Demo.width.nonnegative.proof : Demo.width.nonnegative := by
  leafel_auto

theorem Demo.wider.meaning.proof : Demo.wider.meaning := by
  leafel_auto

theorem Demo.wider.transitive.proof : Demo.wider.transitive := by
  leafel_auto

theorem Demo.wider.total.proof : Demo.wider.total := by
  leafel_auto

theorem Demo.widest.calls_best.order.proof : Demo.widest.calls_best.order := by
  leafel_auto

theorem Demo.widest.calls_best.nonempty.proof : Demo.widest.calls_best.nonempty := by
  leafel_auto

theorem Demo.widest.member.proof : Demo.widest.member := by
  leafel_auto

theorem Demo.widest.widest.proof : Demo.widest.widest := by
  leafel_auto

theorem Demo.scores.calls_largest.nonempty.proof : Demo.scores.calls_largest.nonempty := by
  leafel_auto

theorem Demo.scores.makes_Scores.nonempty.proof : Demo.scores.makes_Scores.nonempty := by
  leafel_auto

theorem Demo.scores.makes_Scores.highest.proof : Demo.scores.makes_Scores.highest := by
  leafel_auto

theorem Demo.beats.meaning.proof : Demo.beats.meaning := by
  leafel_auto

theorem Demo.Scores.calls_largest.nonempty.proof : Demo.Scores.calls_largest.nonempty := by
  leafel_auto

theorem Demo.widest.single.proof : Demo.widest.single := by
  leafel_auto

theorem Demo.euclid.calls_mod.nonzero.proof : Demo.euclid.calls_mod.nonzero := by
  leafel_auto

theorem Demo.euclid.calls_euclid.nonnegative.proof : Demo.euclid.calls_euclid.nonnegative := by
  leafel_auto

theorem Demo.euclid.terminates.proof : Demo.euclid.terminates := by
  leafel_auto

theorem Demo.first.omits.nil.proof : Demo.first.omits.nil := by
  leafel_auto

theorem Demo.half.monotone.proof : Demo.half.monotone := by
  leafel_auto

theorem Demo.size.natAbs.proof : Demo.size.natAbs := by
  leafel_auto

theorem Demo.size.natural.proof : Demo.size.natural := by
  leafel_auto

-- By hand: `Int.gcd` is unchanged by replacing `a` with `a % b`.
theorem Demo.euclid.reference.proof : Demo.euclid.reference := by
  leafel_paths
  · subst ‹b = 0›
    simp only [Bridge.gcdOf, Int.gcd_zero_right]
    omega
  · subst ‹r_2 = _› ‹r = _›
    simp only [Bridge.gcdOf, Int.emod_def, Int.gcd_sub_mul_left_right, Int.gcd_comm]

-- By hand: in a sorted list, the first element is no larger than any other.
theorem Demo.first.lower_bound.proof : Demo.first.lower_bound := by
  leafel_paths
  subst ‹xs = _›
  simp at *
  grind

theorem Demo.span.nonnegative.proof : Demo.span.nonnegative := by
  leafel_auto

theorem Demo.span.in_bags.proof : Demo.span.in_bags := by
  leafel_auto

theorem Demo.best.calls_best.allows'f.proof : Demo.best.calls_best.allows'f := by
  leafel_auto

theorem Demo.best.calls_f.allows.proof : Demo.best.calls_f.allows := by
  leafel_auto

theorem Demo.smallest.calls_best.allows'f.proof : Demo.smallest.calls_best.allows'f := by
  leafel_auto

theorem Demo.widest.calls_best.allows'f.proof : Demo.widest.calls_best.allows'f := by
  leafel_auto
