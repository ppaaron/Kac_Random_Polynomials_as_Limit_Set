import KacFiniteMomentLimitSet.GaussianComplexEuler

set_option autoImplicit false

open Polynomial MeasureTheory KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem filteredGaussianVariance_one (u : ℝ) : filteredGaussianVariance 1 u = Real.cosh u ^ 2 := by
  unfold filteredGaussianVariance
  simp only [eval_one, one_pow, one_mul]
  rw [tsum_geometric_of_lt_one (sq_nonneg (Real.tanh u)) (Real.tanh_sq_lt_one u)]
  have h : 1 - Real.tanh u ^ 2 = (Real.cosh u)⁻¹ ^ 2 := by
    linarith only [tanh_sq_add_sech_sq u]
  rw [h]
  simp only [inv_pow, inv_inv]

theorem filteredGaussianProcess_one (u : ℝ) (sample : ℕ → ℝ) :
    filteredGaussianProcess 1 u sample = (Real.cosh u)⁻¹ * gaussianPowerSeries sample (Real.tanh u) := by
  rw [filteredGaussianProcess, filteredGaussianVariance_one, Real.sqrt_sq (Real.cosh_pos u).le]
  simp only [eval_one, one_mul]
  rw [div_eq_mul_inv, mul_comm]

theorem filteredGaussianProcess_one_ae_path :
    ∀ᵐ sample ∂gaussianCoefficientMeasure, ∀ u : ℝ,
      filteredGaussianProcess 1 u sample = gaussianRegularProcess u sample := by
  filter_upwards [gaussianRegularProcess_ae_path, gaussianAnalyticProcess_powerSeries_ae] with sample hRegular hSeries
  intro u
  rw [filteredGaussianProcess_one, hRegular u, hSeries u]

theorem filteredComplexVariance_one {z : ℂ} (hRe : 0 ≤ z.re) (hIm : |z.im| ≤ 1 / 4) :
    filteredComplexVariance 1 z = Complex.cosh z ^ 2 := by
  unfold filteredComplexVariance gaussianComplexPowerSeries
  simp only [eval_one, one_pow, Complex.ofReal_one, one_mul]
  have ht : ‖Complex.tanh z ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (complex_tanh_strip_lt_one hRe hIm) (by norm_num : (2 : ℕ) ≠ 0)
  rw [tsum_geometric_of_norm_lt_one ht]
  have hc := complex_cosh_strip_ne_zero hRe hIm
  have hIdentity : Complex.cosh z ^ 2 * (1 - Complex.tanh z ^ 2) = 1 := by
    rw [Complex.tanh]
    field_simp
    linear_combination Complex.cosh_sq_sub_sinh_sq z
  have hD : 1 - Complex.tanh z ^ 2 ≠ 0 := by
    intro hZero
    rw [hZero, mul_zero] at hIdentity
    exact zero_ne_one hIdentity
  have hMul := congrArg (fun x : ℂ => x * (1 - Complex.tanh z ^ 2)⁻¹) hIdentity
  simp only [mul_assoc, mul_inv_cancel₀ hD, mul_one, one_mul] at hMul
  exact hMul.symm

theorem complex_cosh_real_part_positive {z : ℂ} (hIm : |z.im| ≤ 1 / 4) : 0 < (Complex.cosh z).re := by
  have hCos : 0 < Real.cos z.im := by
    have hSquare := pow_le_pow_left₀ (abs_nonneg z.im) hIm 2
    simp only [sq_abs] at hSquare
    norm_num at hSquare
    linarith only [Real.one_sub_sq_div_two_le_cos (x := z.im), hSquare]
  have hRe : (Complex.cosh z).re = Real.cosh z.re * Real.cos z.im := by
    simp only [Complex.cosh, Complex.div_re, Complex.add_re, Complex.exp_re, Complex.neg_re,
      Complex.neg_im, Real.cos_neg, Complex.re_ofNat, Complex.im_ofNat, mul_zero, add_zero,
      Complex.normSq_ofNat, Real.cosh_eq]
    ring
  rw [hRe]
  exact mul_pos (Real.cosh_pos _) hCos

theorem filteredGaussianComplexProcess_one {z : ℂ} (hRe : 0 ≤ z.re) (hIm : |z.im| ≤ 1 / 4)
    (sample : ℕ → ℝ) :
    filteredGaussianComplexProcess 1 sample z = gaussianComplexSechSeries sample z := by
  rw [filteredGaussianComplexProcess, filteredComplexVariance_one hRe hIm]
  have hSqrt : Complex.sqrt (Complex.cosh z ^ 2) = Complex.cosh z :=
    Complex.sq_cpow_two_inv (complex_cosh_real_part_positive hIm)
  rw [hSqrt]
  rfl

end KacFiniteMomentLimitSet
