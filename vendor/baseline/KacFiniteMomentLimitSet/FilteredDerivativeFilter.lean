import KacFiniteMomentLimitSet.FilteredDerivativeUpper

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611
open scoped RealInnerProductSpace

namespace KacFiniteMomentLimitSet

noncomputable def filteredDerivativePolynomial (P : ℝ[X]) (u : ℝ) : ℝ[X] :=
  P * (C ((Real.cosh u)⁻¹ ^ 2) * X - C (Real.tanh u * filteredGaussianProjection P u))

noncomputable def filteredDerivativeScalar (P : ℝ[X]) (u : ℝ) : ℝ :=
  Real.sqrt (filteredGaussianVariance (filteredDerivativePolynomial P u) u) /
    (Real.tanh u * Real.sqrt (filteredGaussianVariance P u))

theorem filteredDerivativePolynomial_eval (P : ℝ[X]) (u x : ℝ) :
    (filteredDerivativePolynomial P u).eval x = P.eval x *
      ((Real.cosh u)⁻¹ ^ 2 * x - Real.tanh u * filteredGaussianProjection P u) := by
  simp only [filteredDerivativePolynomial, eval_mul, eval_sub, eval_C, eval_X]

theorem filteredDerivativePolynomial_nonzero {P : ℝ[X]} (hP : P ≠ 0) (u : ℝ) : filteredDerivativePolynomial P u ≠ 0 := by
  apply mul_ne_zero hP
  intro hZero
  have h := congrArg (fun Q : ℝ[X] => Q.coeff 1) hZero
  simp only [coeff_sub, coeff_C_mul, coeff_X_one, mul_one, coeff_C_succ, sub_zero, coeff_zero] at h
  exact (sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos u))).ne' h

theorem filteredDerivativePolynomial_degree (k : ℕ) {P : ℝ[X]} (hP : P.natDegree ≤ k) (u : ℝ) :
    (filteredDerivativePolynomial P u).natDegree ≤ k + 1 := by
  have hLinear : (C ((Real.cosh u)⁻¹ ^ 2) * X - C (Real.tanh u * filteredGaussianProjection P u)).natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans (by simp)
    · rw [natDegree_C]
      norm_num
  exact natDegree_mul_le_of_le hP hLinear

theorem filteredGaussianDerivativeWeight_polynomial {P : ℝ[X]} (hP : P ≠ 0) {u : ℝ} (hu : 2 ≤ u) (n : ℕ) :
    filteredGaussianDerivativeWeight P u n =
      (filteredDerivativePolynomial P u).eval (n : ℝ) * Real.tanh u ^ n /
        (Real.tanh u * Real.sqrt (filteredGaussianVariance P u)) := by
  have hV := filteredGaussianVariance_positive hP hu
  have hy := (filteredGaussian_moment_scale hu).1
  have hSqrt : 0 < Real.sqrt (filteredGaussianVariance P u) := Real.sqrt_pos.mpr hV
  unfold filteredGaussianDerivativeWeight
  rw [polynomialTanhDerivativeWeight_division P hy.ne', filteredDerivativePolynomial_eval]
  field_simp

theorem filteredGaussianDerivativeL2_eq_filtered {P : ℝ[X]} (hP : P ≠ 0) {u : ℝ} (hu : 2 ≤ u) :
    filteredGaussianDerivativeL2 P u = filteredDerivativeScalar P u •
      filteredGaussianProcessL2 (filteredDerivativePolynomial P u) u := by
  have hR := filteredDerivativePolynomial_nonzero hP u
  have hVR := filteredGaussianVariance_positive hR hu
  have hSqrtR : 0 < Real.sqrt (filteredGaussianVariance (filteredDerivativePolynomial P u) u) := Real.sqrt_pos.mpr hVR
  rw [filteredGaussianDerivativeL2_eq_series]
  unfold filteredGaussianProcessL2
  rw [← gaussianWeightedSeriesL2_const_mul]
  congr 1
  funext n
  rw [filteredGaussianDerivativeWeight_polynomial hP hu]
  unfold filteredDerivativeScalar filteredGaussianWeight
  field_simp

theorem filteredGaussianProcessL2_norm_sq {P : ℝ[X]} (hP : P ≠ 0) {u : ℝ} (hu : 2 ≤ u) :
    ‖filteredGaussianProcessL2 P u‖ ^ 2 = 1 := by
  have h := filteredGaussianProcessL2_variance hP hu
  rw [l2_variance_eq, filteredGaussianProcessL2_mean, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero,
    real_inner_self_eq_norm_sq] at h
  exact h

theorem filteredDerivativeScalar_positive {P : ℝ[X]} (hP : P ≠ 0) {u : ℝ} (hu : 2 ≤ u) :
    0 < filteredDerivativeScalar P u := by
  exact div_pos (Real.sqrt_pos.mpr (filteredGaussianVariance_positive (filteredDerivativePolynomial_nonzero hP u) hu))
    (mul_pos (filteredGaussian_moment_scale hu).1 (Real.sqrt_pos.mpr (filteredGaussianVariance_positive hP hu)))

theorem filteredDerivativeScalar_square {P : ℝ[X]} (hP : P ≠ 0) {u : ℝ} (hu : 2 ≤ u) :
    filteredDerivativeScalar P u ^ 2 = variance (filteredGaussianDerivativeL2 P u) gaussianCoefficientMeasure := by
  rw [filteredGaussianDerivativeL2_variance_eq_norm_sq, filteredGaussianDerivativeL2_eq_filtered hP hu,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    filteredGaussianProcessL2_norm_sq (filteredDerivativePolynomial_nonzero hP u) hu, mul_one]

theorem filteredDerivativeScalar_uniform_bound (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k → ∀ u : ℝ, 2 ≤ u →
      0 < filteredDerivativeScalar P u ∧ filteredDerivativeScalar P u ≤ B := by
  obtain ⟨C, hC, hUpper⟩ := filteredGaussianDerivativeL2_variance_uniform_upper k
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  intro P hP hDegree u hu
  refine ⟨filteredDerivativeScalar_positive hP hu, ?_⟩
  have h := hUpper P hP hDegree u hu
  rw [← filteredDerivativeScalar_square hP hu] at h
  exact Real.le_sqrt_of_sq_le h

end KacFiniteMomentLimitSet
