import KacFiniteMomentLimitSet.GaussianWeightedSeries

set_option autoImplicit false

open MeasureTheory KacLimitSet2611
open scoped RealInnerProductSpace

namespace KacFiniteMomentLimitSet

theorem gaussianWeightedSeriesL2_const_mul (c : ℝ) (a : ℕ → ℝ) :
    gaussianWeightedSeriesL2 (fun n => c * a n) = c • gaussianWeightedSeriesL2 a := by
  simp only [gaussianWeightedSeriesL2, mul_smul, tsum_const_smul'']

theorem gaussianWeightedSeriesL2_sub {a b : ℕ → ℝ}
    (ha : Summable (fun n => |a n|)) (hb : Summable (fun n => |b n|)) :
    gaussianWeightedSeriesL2 (fun n => a n - b n) = gaussianWeightedSeriesL2 a - gaussianWeightedSeriesL2 b := by
  simp only [gaussianWeightedSeriesL2, sub_smul]
  exact (gaussianWeightedSeriesL2_summable ha).tsum_sub (gaussianWeightedSeriesL2_summable hb)

theorem gaussianWeightedSeriesL2_norm_sq {a : ℕ → ℝ} (ha : Summable (fun n => |a n|)) :
    ‖gaussianWeightedSeriesL2 a‖ ^ 2 = ∑' n, a n ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, gaussianWeightedSeriesL2_inner ha ha]
  simp only [pow_two]

end KacFiniteMomentLimitSet
