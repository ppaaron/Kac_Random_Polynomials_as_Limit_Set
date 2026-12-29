import KacFiniteMomentLimitSet.ExponentialThresholdSum

set_option autoImplicit false

open MeasureTheory Set Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem measureReal_threshold_assignment_union_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P] {C T : ℕ} {A : ℝ} (hA : 0 < A)
    (E : (ι → Fin (C + 1)) → Set Ω)
    (hTail : ∀ z, P.real (E z) ≤ Real.exp (-(A * ∑ i, ((z i).val : ℝ)))) :
    P.real (⋃ z : ι → Fin (C + 1), if T ≤ ∑ i, (z i).val then E z else ∅) ≤
      Real.exp (-(A / 2 * (T : ℝ))) * ((1 - Real.exp (-(A / 2)))⁻¹) ^ Fintype.card ι := by
  classical
  let F (z : ι → Fin (C + 1)) := if T ≤ ∑ i, (z i).val then E z else ∅
  have hEach (z : ι → Fin (C + 1)) : P.real (F z) ≤
      Real.exp (-(A / 2 * (T : ℝ))) * Real.exp (-(A / 2 * ∑ i, ((z i).val : ℝ))) := by
    by_cases hz : T ≤ ∑ i, (z i).val
    · dsimp only [F]
      rw [if_pos hz]
      refine (hTail z).trans ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hSum : (T : ℝ) ≤ ∑ i, ((z i).val : ℝ) := by exact_mod_cast hz
      have hMul := mul_le_mul_of_nonneg_left hSum hA.le
      nlinarith only [hMul]
    · dsimp only [F]
      rw [if_neg hz, measureReal_empty]
      positivity
  calc
    _ ≤ ∑ z : ι → Fin (C + 1), P.real (F z) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ z : ι → Fin (C + 1), Real.exp (-(A / 2 * (T : ℝ))) *
        Real.exp (-(A / 2 * ∑ i, ((z i).val : ℝ))) := Finset.sum_le_sum (fun z _ => hEach z)
    _ = Real.exp (-(A / 2 * (T : ℝ))) *
        ∑ z : ι → Fin (C + 1), Real.exp (-(A / 2 * ∑ i, ((z i).val : ℝ))) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (finite_exponential_threshold_assignment_sum_le (show 0 < A / 2 by positivity) C) (Real.exp_pos _).le

end KacFiniteMomentLimitSet
