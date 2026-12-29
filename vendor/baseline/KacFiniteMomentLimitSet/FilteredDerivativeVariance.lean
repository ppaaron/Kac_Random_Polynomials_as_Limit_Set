import KacFiniteMomentLimitSet.FilteredGaussianDerivative
import KacFiniteMomentLimitSet.GeometricResidualForm

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611
open scoped RealInnerProductSpace

namespace KacFiniteMomentLimitSet

noncomputable def filteredGaussianProjection (P : ℝ[X]) (u : ℝ) : ℝ :=
  ⟪polynomialGaussianSeriesL2 P u, polynomialGaussianDerivativeL2 P u⟫ / filteredGaussianVariance P u

noncomputable def filteredGaussianDerivativeWeight (P : ℝ[X]) (u : ℝ) (n : ℕ) : ℝ :=
  (Real.sqrt (filteredGaussianVariance P u))⁻¹ *
    (polynomialTanhDerivativeWeight P n u - filteredGaussianProjection P u * (P.eval (n : ℝ) * Real.tanh u ^ n))

theorem filteredGaussianDerivativeWeight_absolute_summable (P : ℝ[X]) (u : ℝ) :
    Summable (fun n => |filteredGaussianDerivativeWeight P u n|) := by
  exact (((polynomialTanhDerivativeWeight_absolute_summable P u).of_abs.sub
    ((summable_abs_polynomial_geometric P (Real.abs_tanh_lt_one u)).of_abs.mul_left
      (filteredGaussianProjection P u))).mul_left (Real.sqrt (filteredGaussianVariance P u))⁻¹).abs

theorem filteredGaussianDerivativeL2_eq_series (P : ℝ[X]) (u : ℝ) :
    filteredGaussianDerivativeL2 P u = gaussianWeightedSeriesL2 (filteredGaussianDerivativeWeight P u) := by
  have hA := polynomialTanhDerivativeWeight_absolute_summable P u
  have hB := ((summable_abs_polynomial_geometric P (Real.abs_tanh_lt_one u)).of_abs.mul_left
    (filteredGaussianProjection P u)).abs
  symm
  unfold filteredGaussianDerivativeWeight
  rw [gaussianWeightedSeriesL2_const_mul, gaussianWeightedSeriesL2_sub hA hB,
    gaussianWeightedSeriesL2_const_mul]
  rfl

theorem filteredGaussianDerivativeL2_hasGaussianLaw (P : ℝ[X]) (u : ℝ) :
    HasGaussianLaw (filteredGaussianDerivativeL2 P u) gaussianCoefficientMeasure := by
  rw [filteredGaussianDerivativeL2_eq_series]
  exact gaussianWeightedSeriesL2_hasGaussianLaw (filteredGaussianDerivativeWeight_absolute_summable P u)

theorem filteredGaussianDerivativeL2_mean (P : ℝ[X]) (u : ℝ) :
    (∫ ω, filteredGaussianDerivativeL2 P u ω ∂gaussianCoefficientMeasure) = 0 := by
  rw [filteredGaussianDerivativeL2_eq_series]
  exact gaussianWeightedSeriesL2_mean (filteredGaussianDerivativeWeight_absolute_summable P u)

theorem filteredGaussian_moment_scale {u : ℝ} (hu : 2 ≤ u) :
    0 < Real.tanh u ∧ 0 < (Real.cosh u)⁻¹ ^ 2 ∧ (Real.cosh u)⁻¹ ^ 2 ≤ 1 / 2 ∧
      Real.tanh u ^ 2 = 1 - (Real.cosh u)⁻¹ ^ 2 := by
  have hy : 0 < Real.tanh u := by
    simpa only [Real.tanh_zero] using real_tanh_strictMono (by linarith only [hu] : (0 : ℝ) < u)
  have hCosh : 3 / 2 ≤ Real.cosh u := by
    rw [Real.cosh_eq]
    linarith only [Real.add_one_le_exp u, Real.exp_pos (-u), hu]
  have hτ : (Real.cosh u)⁻¹ ^ 2 ≤ 1 / 2 := by
    rw [inv_pow, inv_eq_one_div]
    apply (div_le_iff₀ (sq_pos_of_pos (Real.cosh_pos u))).mpr
    nlinarith only [hCosh]
  exact ⟨hy, sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos u)), hτ, by
    linarith only [tanh_sq_add_sech_sq u]⟩

theorem polynomialTanhDerivativeWeight_division (P : ℝ[X]) {u : ℝ} (hu : Real.tanh u ≠ 0) (n : ℕ) :
    polynomialTanhDerivativeWeight P n u =
      ((Real.cosh u)⁻¹ ^ 2) * (n : ℝ) * P.eval (n : ℝ) * Real.tanh u ^ n / Real.tanh u := by
  cases n with
  | zero => simp only [polynomialTanhDerivativeWeight, Nat.cast_zero, zero_mul, mul_zero, zero_div]
  | succ n =>
    simp only [polynomialTanhDerivativeWeight, Nat.succ_sub_one, pow_succ]
    field_simp
    <;> ring

theorem filteredGaussianDerivativeWeight_square {P : ℝ[X]} (hP : P ≠ 0) {u : ℝ} (hu : 2 ≤ u) (n : ℕ) :
    filteredGaussianDerivativeWeight P u n ^ 2 =
      (((Real.cosh u)⁻¹ ^ 2 * (n : ℝ) - Real.tanh u * filteredGaussianProjection P u) ^ 2 *
        P.eval (n : ℝ) ^ 2 * (Real.tanh u ^ 2) ^ n) /
        (Real.tanh u ^ 2 * filteredGaussianVariance P u) := by
  have hV := filteredGaussianVariance_positive hP hu
  have hy := (filteredGaussian_moment_scale hu).1
  have hSqrt : 0 < Real.sqrt (filteredGaussianVariance P u) := Real.sqrt_pos.mpr hV
  have hWeight : filteredGaussianDerivativeWeight P u n =
      (((Real.cosh u)⁻¹ ^ 2 * (n : ℝ) - Real.tanh u * filteredGaussianProjection P u) *
        P.eval (n : ℝ) * Real.tanh u ^ n) /
        (Real.tanh u * Real.sqrt (filteredGaussianVariance P u)) := by
    unfold filteredGaussianDerivativeWeight
    rw [polynomialTanhDerivativeWeight_division P hy.ne']
    field_simp
    <;> ring
  rw [hWeight, div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hV.le]
  congr 2
  rw [← pow_mul, ← pow_mul, Nat.mul_comm n 2]

theorem filteredGaussianDerivativeL2_variance_formula {P : ℝ[X]} (hP : P ≠ 0) {u : ℝ} (hu : 2 ≤ u) :
    variance (filteredGaussianDerivativeL2 P u) gaussianCoefficientMeasure =
      (∑' n : ℕ, ((Real.cosh u)⁻¹ ^ 2 * (n : ℝ) - Real.tanh u * filteredGaussianProjection P u) ^ 2 *
        P.eval (n : ℝ) ^ 2 * (Real.tanh u ^ 2) ^ n) /
        (Real.tanh u ^ 2 * filteredGaussianVariance P u) := by
  rw [filteredGaussianDerivativeL2_eq_series, gaussianWeightedSeriesL2_variance
    (filteredGaussianDerivativeWeight_absolute_summable P u)]
  simp_rw [filteredGaussianDerivativeWeight_square hP hu]
  exact tsum_div_const

theorem filteredGaussianDerivativeL2_variance_uniform_lower (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k → ∀ u : ℝ, 2 ≤ u →
      c ≤ variance (filteredGaussianDerivativeL2 P u) gaussianCoefficientMeasure := by
  obtain ⟨c, hc, hResidual⟩ := polynomial_geometric_residual_lower k
  refine ⟨c, hc, ?_⟩
  intro P hP hDegree u hu
  obtain ⟨hy, hτ, hτ₁, hTanh⟩ := filteredGaussian_moment_scale hu
  have hV := filteredGaussianVariance_positive hP hu
  obtain ⟨_, hLower⟩ := hResidual _ hτ hτ₁ P hDegree (Real.tanh u * filteredGaussianProjection P u)
  simp_rw [← hTanh] at hLower
  change c * filteredGaussianVariance P u ≤ _ at hLower
  rw [filteredGaussianDerivativeL2_variance_formula hP hu]
  apply (le_div_iff₀ (mul_pos (sq_pos_of_pos hy) hV)).mpr
  have hy₁ : Real.tanh u ^ 2 ≤ 1 :=
    pow_le_one₀ hy.le (Real.tanh_lt_one u).le
  calc
    c * (Real.tanh u ^ 2 * filteredGaussianVariance P u) =
        (c * Real.tanh u ^ 2) * filteredGaussianVariance P u := by ring
    _ ≤ c * filteredGaussianVariance P u :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc.le hy₁) hV.le
    _ ≤ _ := hLower

end KacFiniteMomentLimitSet
