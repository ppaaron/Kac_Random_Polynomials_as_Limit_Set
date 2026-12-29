import KacLimitSet2611.L2RandomMoments

set_option autoImplicit false

open MeasureTheory ProbabilityTheory KacLimitSet2611 Finset Matrix
open scoped RealInnerProductSpace

namespace KacFiniteMomentLimitSet

theorem centered_l2_weighted_mean {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (Y : ι → Lp ℝ 2 μ)
    (hY : ∀ i, (∫ sample, Y i sample ∂μ) = 0) (a : ι → ℝ) :
    (∫ sample, (∑ i, a i • Y i : Lp ℝ 2 μ) sample ∂μ) = 0 := by
  rw [l2_integral_eq_inner_one, inner_sum]
  apply sum_eq_zero
  intro i _
  rw [real_inner_smul_right, ← l2_integral_eq_inner_one, hY, mul_zero]

theorem centered_l2_weighted_variance_gram {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (Y : ι → Lp ℝ 2 μ)
    (hY : ∀ i, (∫ sample, Y i sample ∂μ) = 0) (a : ι → ℝ) :
    variance (∑ i, a i • Y i : Lp ℝ 2 μ) μ = a ⬝ᵥ (Matrix.gram ℝ Y *ᵥ a) := by
  rw [l2_variance_eq, centered_l2_weighted_mean Y hY a,
    zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero]
  simpa only [star_trivial] using (Matrix.star_dotProduct_gram_mulVec Y a a).symm

theorem centered_l2_covariance_gram {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (Y : ι → Lp ℝ 2 μ)
    (hY : ∀ i, (∫ sample, Y i sample ∂μ) = 0) (i j : ι) :
    covariance (Y i) (Y j) μ = Matrix.gram ℝ Y i j := by
  rw [l2_covariance_eq, hY, hY, zero_mul, sub_zero]
  rfl

end KacFiniteMomentLimitSet
