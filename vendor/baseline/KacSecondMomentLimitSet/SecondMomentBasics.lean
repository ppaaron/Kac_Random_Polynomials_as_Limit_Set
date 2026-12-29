import KacSecondMomentLimitSet.PaperStatements
import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false

open MeasureTheory

namespace KacSecondMomentLimitSet

theorem standardized_finite_second_moment {ν : Measure ℝ} (hStd : Standardized ν) :
    FiniteSecondMoment ν := by
  apply Integrable.of_integral_ne_zero
  rw [hStd.2]
  norm_num

theorem finite_second_moment_memLp {ν : Measure ℝ} (hM : FiniteSecondMoment ν) :
    MemLp (fun x : ℝ => x) 2 ν :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hM

theorem finite_second_moment_integrable {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hM : FiniteSecondMoment ν) : Integrable (fun x : ℝ => x) ν :=
  (finite_second_moment_memLp hM).integrable (by norm_num)

theorem finite_second_moment_abs_rpow_two {ν : Measure ℝ} (hM : FiniteSecondMoment ν) :
    Integrable (fun x : ℝ => |x| ^ (2 : ℝ)) ν := by
  simpa only [Real.rpow_two, sq_abs] using hM

theorem second_moment_nonneg {ν : Measure ℝ} : 0 ≤ ∫ x : ℝ, x ^ 2 ∂ν :=
  integral_nonneg (fun _ => sq_nonneg _)

end KacSecondMomentLimitSet
