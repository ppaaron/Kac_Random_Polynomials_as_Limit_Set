import Mathlib

set_option autoImplicit false

/-! Quantitative complex kernel bounds in a fixed horizontal strip. -/

namespace KacFiniteMomentLimitSet

theorem cayley_denominator_norm_lower {q : ℂ} (hq : 0 ≤ q.re) :
    1 ≤ ‖1 + q‖ := by
  have h : ‖1 + q‖ ^ 2 = 1 + ‖q‖ ^ 2 + 2 * q.re := by
    simpa [Complex.normSq_eq_norm_sq, add_comm, mul_comm] using Complex.normSq_add q 1
  nlinarith [norm_nonneg (1 + q), sq_nonneg ‖q‖]

theorem cayley_norm_gap {q : ℂ} (hSmall : ‖q‖ ≤ 1) (hRe : ‖q‖ / 2 ≤ q.re) :
    ‖(1 - q) / (1 + q)‖ ≤ 1 - ‖q‖ / 4 := by
  have hq : 0 ≤ q.re := (by positivity : (0 : ℝ) ≤ ‖q‖ / 2).trans hRe
  have hD := cayley_denominator_norm_lower hq
  have hD0 : 0 < ‖1 + q‖ := zero_lt_one.trans_le hD
  have hD2 : ‖1 + q‖ ≤ 2 := by
    have h := norm_add_le (1 : ℂ) q
    simp only [norm_one] at h
    linarith
  have hSquares : ‖1 - q‖ ^ 2 = ‖1 + q‖ ^ 2 - 4 * q.re := by
    have ha := Complex.normSq_add (1 : ℂ) q
    have hs := Complex.normSq_sub (1 : ℂ) q
    simp only [Complex.normSq_eq_norm_sq, norm_one, one_pow, one_mul,
      Complex.conj_re] at ha hs
    linarith
  have hNum : ‖1 - q‖ ≤ ‖1 + q‖ := by
    nlinarith [norm_nonneg (1 - q), norm_nonneg (1 + q)]
  have hr : ‖(1 - q) / (1 + q)‖ ≤ 1 := by
    rw [norm_div]
    exact (div_le_one hD0).mpr hNum
  have hRel : ‖(1 - q) / (1 + q)‖ ^ 2 * ‖1 + q‖ ^ 2 =
      ‖1 + q‖ ^ 2 - 4 * q.re := by
    rw [norm_div, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hD0.ne')]
    exact hSquares
  have hDsq : ‖1 + q‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (1 + q)]
  have hrSq : ‖(1 - q) / (1 + q)‖ ^ 2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) hr
  have hProd := mul_nonneg (sub_nonneg.mpr hrSq) (sub_nonneg.mpr hDsq)
  nlinarith [sq_nonneg (1 - ‖(1 - q) / (1 + q)‖)]

theorem cayley_one_sub_norm {q : ℂ} (hq : 0 ≤ q.re) :
    ‖1 - (1 - q) / (1 + q)‖ ≤ 2 * ‖q‖ := by
  have hD := cayley_denominator_norm_lower hq
  have hD0 : (1 + q) ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans_le hD))
  have hEq : 1 - (1 - q) / (1 + q) = 2 * q / (1 + q) := by
    field_simp
    ring
  rw [hEq, norm_div, norm_mul]
  norm_num
  exact div_le_self (show 0 ≤ 2 * ‖q‖ by positivity) hD

theorem complex_tanh_exp_negative (z : ℂ) :
    Complex.tanh z = (1 - Complex.exp (-2 * z)) / (1 + Complex.exp (-2 * z)) := by
  have hExp : Complex.exp (-2 * z) = (Complex.exp z)⁻¹ ^ 2 := by
    rw [show -2 * z = -z + -z by ring, Complex.exp_add, Complex.exp_neg]
    ring
  rw [Complex.tanh, Complex.sinh, Complex.cosh, Complex.exp_neg, hExp]
  field_simp

theorem complex_negative_exp_strip {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) :
    ‖Complex.exp (-2 * z)‖ ≤ 1 ∧
      ‖Complex.exp (-2 * z)‖ / 2 ≤ (Complex.exp (-2 * z)).re := by
  have hIm := abs_le.mp hy
  have hCos : (1 : ℝ) / 2 ≤ Real.cos (-2 * z.im) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := -2 * z.im)
    have hSq : (-2 * z.im) ^ 2 ≤ (1 : ℝ) / 4 := by
      nlinarith [sq_nonneg (z.im - 1 / 4), sq_nonneg (z.im + 1 / 4)]
    linarith
  simp only [Complex.norm_exp, Complex.exp_re, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat,
    neg_zero, zero_mul, sub_zero, add_zero]
  exact ⟨Real.exp_le_one_iff.mpr (by linarith), by
    have h := mul_le_mul_of_nonneg_left hCos (Real.exp_pos (-2 * z.re)).le
    linarith⟩

theorem complex_tanh_strip_bounds {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) :
    ‖Complex.tanh z‖ ≤ 1 - Real.exp (-2 * z.re) / 4 ∧
      ‖1 - Complex.tanh z‖ ≤ 2 * Real.exp (-2 * z.re) := by
  obtain ⟨hSmall, hRe⟩ := complex_negative_exp_strip hx hy
  rw [complex_tanh_exp_negative]
  have hNorm : ‖Complex.exp (-2 * z)‖ = Real.exp (-2 * z.re) := by
    simp [Complex.norm_exp]
  have hRe0 : 0 ≤ (Complex.exp (-2 * z)).re :=
    (by positivity : (0 : ℝ) ≤ ‖Complex.exp (-2 * z)‖ / 2).trans hRe
  exact ⟨by simpa only [hNorm] using cayley_norm_gap hSmall hRe,
    by simpa only [hNorm] using cayley_one_sub_norm hRe0⟩

theorem complex_cosh_exp_negative (z : ℂ) :
    Complex.cosh z = Complex.exp z * (1 + Complex.exp (-2 * z)) / 2 := by
  have hExp : Complex.exp z * Complex.exp (-2 * z) = Complex.exp (-z) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [Complex.cosh, mul_add, mul_one, hExp]

theorem complex_cosh_strip_ne_zero {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) :
    Complex.cosh z ≠ 0 := by
  obtain ⟨_, hRe⟩ := complex_negative_exp_strip hx hy
  have hRe0 : 0 ≤ (Complex.exp (-2 * z)).re :=
    (by positivity : (0 : ℝ) ≤ ‖Complex.exp (-2 * z)‖ / 2).trans hRe
  have hD := cayley_denominator_norm_lower hRe0
  have hD0 : 1 + Complex.exp (-2 * z) ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans_le hD))
  rw [complex_cosh_exp_negative]
  exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hD0) (by norm_num)

theorem complex_sech_strip_bound {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) :
    ‖(Complex.cosh z)⁻¹‖ ≤ 2 * Real.exp (-z.re) := by
  obtain ⟨_, hRe⟩ := complex_negative_exp_strip hx hy
  have hRe0 : 0 ≤ (Complex.exp (-2 * z)).re :=
    (by positivity : (0 : ℝ) ≤ ‖Complex.exp (-2 * z)‖ / 2).trans hRe
  have hD := cayley_denominator_norm_lower hRe0
  calc
    _ = 2 * Real.exp (-z.re) / ‖1 + Complex.exp (-2 * z)‖ := by
      rw [complex_cosh_exp_negative, norm_inv, norm_div, norm_mul, Complex.norm_exp]
      norm_num
      rw [Real.exp_neg]
      field_simp
    _ ≤ _ := div_le_self (by positivity) hD

theorem complex_tanh_strip_lt_one {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) :
    ‖Complex.tanh z‖ < 1 := by
  have h := (complex_tanh_strip_bounds hx hy).1
  linarith [Real.exp_pos (-2 * z.re)]

theorem complex_kac_kernel_decay {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) (j : ℕ) :
    ‖(Complex.cosh z)⁻¹ * Complex.tanh z ^ j‖ ≤
      2 * Real.exp (-z.re) * Real.exp (-(j : ℝ) * Real.exp (-2 * z.re) / 4) := by
  let a := Real.exp (-2 * z.re) / 4
  have hT := (complex_tanh_strip_bounds hx hy).1
  have hBase : ‖Complex.tanh z‖ ≤ Real.exp (-a) := by
    have h := Real.add_one_le_exp (-a)
    dsimp only [a] at h ⊢
    linarith
  have hPower : ‖Complex.tanh z‖ ^ j ≤ Real.exp (-(j : ℝ) * Real.exp (-2 * z.re) / 4) := by
    calc
      _ ≤ Real.exp (-a) ^ j := pow_le_pow_left₀ (norm_nonneg _) hBase j
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; dsimp only [a]; ring
  rw [norm_mul, norm_pow]
  exact mul_le_mul (complex_sech_strip_bound hx hy) hPower (pow_nonneg (norm_nonneg _) _) (by positivity)

theorem complex_kac_kernel_analytic {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) (j : ℕ) :
    AnalyticAt ℂ (fun w => (Complex.cosh w)⁻¹ * Complex.tanh w ^ j) z := by
  have hC := complex_cosh_strip_ne_zero hx hy
  have hT : AnalyticAt ℂ Complex.tanh z :=
    Complex.analyticAt_sinh.div Complex.analyticAt_cosh hC
  exact (Complex.analyticAt_cosh.inv hC).mul (hT.pow j)

end KacFiniteMomentLimitSet
