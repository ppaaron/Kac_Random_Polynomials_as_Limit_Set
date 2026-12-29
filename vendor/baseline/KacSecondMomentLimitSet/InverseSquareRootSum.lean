import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem one_div_sqrt_le_sqrt_increment (n : ℕ) :
    1 / Real.sqrt ((n : ℝ) + 1) ≤
      2 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ)) := by
  have hN : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hP : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hMono : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hA := Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity)
  have hB := Real.sq_sqrt hN
  apply (div_le_iff₀ hP).mpr
  have hMul := mul_le_mul_of_nonneg_left
    (show Real.sqrt ((n : ℝ) + 1) + Real.sqrt (n : ℝ) ≤
      2 * Real.sqrt ((n : ℝ) + 1) by linarith only [hMono])
    (sub_nonneg.mpr hMono)
  nlinarith only [hMul, hA, hB]

theorem sum_inverse_square_root_le (n : ℕ) :
    (∑ i ∈ range n, 1 / Real.sqrt ((i : ℝ) + 1)) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      have h := one_div_sqrt_le_sqrt_increment n
      push_cast
      linarith only [ih, h]

end KacSecondMomentLimitSet
