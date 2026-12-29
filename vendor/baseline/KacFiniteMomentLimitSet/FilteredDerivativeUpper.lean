import KacFiniteMomentLimitSet.FilteredDerivativeVariance
import KacFiniteMomentLimitSet.GeometricSecondMoment

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611
open scoped RealInnerProductSpace

namespace KacFiniteMomentLimitSet

theorem filteredGaussianDerivativeL2_variance_eq_norm_sq (P : ℝ[X]) (u : ℝ) :
    variance (filteredGaussianDerivativeL2 P u) gaussianCoefficientMeasure = ‖filteredGaussianDerivativeL2 P u‖ ^ 2 := by
  rw [l2_variance_eq, filteredGaussianDerivativeL2_mean, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero,
    real_inner_self_eq_norm_sq]

theorem filteredGaussianDerivativeL2_variance_le_raw {P : ℝ[X]} (hP : P ≠ 0) {u : ℝ} (hu : 2 ≤ u) :
    variance (filteredGaussianDerivativeL2 P u) gaussianCoefficientMeasure ≤
      ‖polynomialGaussianDerivativeL2 P u‖ ^ 2 / filteredGaussianVariance P u := by
  have hV := filteredGaussianVariance_positive hP hu
  have hNorm : ‖polynomialGaussianSeriesL2 P u‖ ^ 2 = filteredGaussianVariance P u := by
    rw [← real_inner_self_eq_norm_sq, polynomialGaussianSeriesL2_self_inner]
  have hProjection :
      ‖polynomialGaussianDerivativeL2 P u - filteredGaussianProjection P u • polynomialGaussianSeriesL2 P u‖ ^ 2 =
        ‖polynomialGaussianDerivativeL2 P u‖ ^ 2 -
          ⟪polynomialGaussianSeriesL2 P u, polynomialGaussianDerivativeL2 P u⟫ ^ 2 / filteredGaussianVariance P u := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      hNorm]
    unfold filteredGaussianProjection
    rw [real_inner_comm (polynomialGaussianDerivativeL2 P u) (polynomialGaussianSeriesL2 P u)]
    field_simp
    <;> ring
  have hLower : 0 ≤ ⟪polynomialGaussianSeriesL2 P u, polynomialGaussianDerivativeL2 P u⟫ ^ 2 /
      filteredGaussianVariance P u := div_nonneg (sq_nonneg _) hV.le
  rw [filteredGaussianDerivativeL2_variance_eq_norm_sq, filteredGaussianDerivativeL2,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hV.le]
  change (filteredGaussianVariance P u)⁻¹ *
    ‖polynomialGaussianDerivativeL2 P u - filteredGaussianProjection P u • polynomialGaussianSeriesL2 P u‖ ^ 2 ≤ _
  rw [hProjection]
  calc
    _ ≤ (filteredGaussianVariance P u)⁻¹ * ‖polynomialGaussianDerivativeL2 P u‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (sub_le_self _ hLower) (inv_pos.mpr hV).le
    _ = _ := by ring

theorem polynomialGaussianDerivativeL2_norm_sq {u : ℝ} (hy : Real.tanh u ≠ 0) (P : ℝ[X]) :
    ‖polynomialGaussianDerivativeL2 P u‖ ^ 2 =
      (∑' n : ℕ, (((Real.cosh u)⁻¹ ^ 2) * (n : ℝ)) ^ 2 * P.eval (n : ℝ) ^ 2 * (Real.tanh u ^ 2) ^ n) /
        Real.tanh u ^ 2 := by
  rw [polynomialGaussianDerivativeL2, gaussianWeightedSeriesL2_norm_sq
    (polynomialTanhDerivativeWeight_absolute_summable P u)]
  have hTerm (n : ℕ) : polynomialTanhDerivativeWeight P n u ^ 2 =
      (((Real.cosh u)⁻¹ ^ 2) * (n : ℝ)) ^ 2 * P.eval (n : ℝ) ^ 2 * (Real.tanh u ^ 2) ^ n /
        Real.tanh u ^ 2 := by
    rw [polynomialTanhDerivativeWeight_division P hy, div_pow, mul_pow, mul_pow, mul_pow]
    congr 2
    rw [← pow_mul, ← pow_mul, Nat.mul_comm n 2]
  simp_rw [hTerm]
  exact tsum_div_const

theorem filteredGaussianDerivativeL2_variance_uniform_upper (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k → ∀ u : ℝ, 2 ≤ u →
      variance (filteredGaussianDerivativeL2 P u) gaussianCoefficientMeasure ≤ C := by
  obtain ⟨C, hC, hSecond⟩ := polynomial_geometric_second_moment_bound k
  refine ⟨2 * C, mul_pos (by norm_num) hC, ?_⟩
  intro P hP hDegree u hu
  obtain ⟨hy, hτ, hτ₁, hTanh⟩ := filteredGaussian_moment_scale hu
  have hV := filteredGaussianVariance_positive hP hu
  obtain ⟨_, hUpper⟩ := hSecond _ hτ hτ₁ P hDegree
  simp_rw [← hTanh] at hUpper
  change _ ≤ C * filteredGaussianVariance P u at hUpper
  have hRaw := filteredGaussianDerivativeL2_variance_le_raw hP hu
  rw [polynomialGaussianDerivativeL2_norm_sq hy.ne' P] at hRaw
  apply hRaw.trans
  rw [div_le_iff₀ hV, div_le_iff₀ (sq_pos_of_pos hy)]
  have hTauLower : (1 : ℝ) / 2 ≤ Real.tanh u ^ 2 := by linarith only [hTanh, hτ₁]
  have hCoefficient : C * filteredGaussianVariance P u ≤
      2 * C * filteredGaussianVariance P u * Real.tanh u ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hTauLower (mul_nonneg hC.le hV.le)
    nlinarith only [h]
  exact hUpper.trans hCoefficient

end KacFiniteMomentLimitSet
