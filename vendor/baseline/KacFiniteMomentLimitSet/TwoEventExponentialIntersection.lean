import Mathlib

set_option autoImplicit false

open MeasureTheory Set

namespace KacFiniteMomentLimitSet

theorem measureReal_inter_le_exp_half_sum
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (E F : Set Ω) {A x y : ℝ} (hA : 0 ≤ A)
    (hE : μ.real E ≤ Real.exp (-(2 * A * x)))
    (hF : μ.real F ≤ Real.exp (-(2 * A * y))) :
    μ.real (E ∩ F) ≤ Real.exp (-(A * (x + y))) := by
  rcases le_total x y with hxy | hyx
  · refine (measureReal_mono Set.inter_subset_right).trans (hF.trans (Real.exp_le_exp.mpr ?_))
    nlinarith [mul_nonneg hA (sub_nonneg.mpr hxy)]
  · refine (measureReal_mono Set.inter_subset_left).trans (hE.trans (Real.exp_le_exp.mpr ?_))
    nlinarith [mul_nonneg hA (sub_nonneg.mpr hyx)]

end KacFiniteMomentLimitSet
