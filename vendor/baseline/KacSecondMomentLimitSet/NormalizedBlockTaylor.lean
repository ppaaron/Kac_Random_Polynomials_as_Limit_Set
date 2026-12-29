import KacSecondMomentLimitSet.ShiftedBlockBounds

set_option autoImplicit false

open Polynomial Metric Set Finset KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem complex_sech_block_taylor_error_bound {a : ℕ → ℂ} {l n : ℕ} {m H : ℝ}
    (hm : 0 < m) (hH : 0 ≤ H) (hDegree : ((l + n : ℕ) : ℝ) ≤ 2 * m)
    (hPrefix : ∀ k ≤ n, ‖∑ j ∈ range (k + 1), a j‖ ≤ H) (q : ℕ)
    {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4)
    (hSmall : 2 * m * Real.exp (-2 * z.re) ≤ 1 / 2) :
    ‖(Complex.cosh z)⁻¹ * ((shiftedBlockPolynomial a l n).eval (Complex.tanh z) -
      (polynomialTaylorTruncation (shiftedBlockPolynomial a l n) 1 q).eval (Complex.tanh z))‖ ≤
      (12 * Real.exp 4 * H) * Real.exp (-z.re) * (2 * m * Real.exp (-2 * z.re)) ^ (q + 1) := by
  have hNear : m * ‖Complex.tanh z - 1‖ ≤ 2 * m * Real.exp (-2 * z.re) := by
    have hh := mul_le_mul_of_nonneg_left (complex_tanh_strip_bounds hx hy).2 hm.le
    rw [norm_sub_rev] at hh
    nlinarith only [hh]
  have hTail := shifted_block_taylor_remainder_bound hm hH hDegree hPrefix q (Complex.tanh z) (hNear.trans hSmall)
  rw [norm_mul]
  calc
    _ ≤ (2 * Real.exp (-z.re)) * ((6 * Real.exp 4 * H) * (m * ‖Complex.tanh z - 1‖) ^ (q + 1)) :=
      mul_le_mul (complex_sech_strip_bound hx hy) hTail (norm_nonneg _) (by positivity)
    _ ≤ (2 * Real.exp (-z.re)) * ((6 * Real.exp 4 * H) * (2 * m * Real.exp (-2 * z.re)) ^ (q + 1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hNear _) (by positivity)
    _ = _ := by ring

theorem block_sqrt_exponential_scale {m : ℝ} (hm : 0 < m) (u : ℝ) :
    Real.sqrt m * Real.exp (-u) = Real.exp (-(u - (1 / 2) * Real.log m)) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hm, ← Real.exp_add]
  congr 1
  ring

theorem block_length_exponential_scale {m : ℝ} (hm : 0 < m) (u : ℝ) :
    m * Real.exp (-2 * u) = Real.exp (-2 * (u - (1 / 2) * Real.log m)) := by
  calc
    _ = Real.exp (Real.log m) * Real.exp (-2 * u) := by rw [Real.exp_log hm]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

noncomputable def blockTaylorConstant (q : ℕ) : ℝ := 12 * Real.exp 4 * (2 : ℝ) ^ (q + 1)

theorem blockTaylorConstant_ge_one (q : ℕ) : 1 ≤ blockTaylorConstant q := by
  have he : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  have hp : 1 ≤ (2 : ℝ) ^ (q + 1) := one_le_pow₀ (by norm_num)
  have hh := mul_le_mul he hp (by norm_num : (0 : ℝ) ≤ 1) (Real.exp_pos 4).le
  dsimp only [blockTaylorConstant]
  nlinarith only [hh]

theorem normalized_taylor_scale_identity {m : ℝ} (hm : 0 < m) (u : ℝ) (q : ℕ) :
    (Real.sqrt m * Real.exp (-u)) * (2 * m * Real.exp (-2 * u)) ^ (q + 1) =
      (2 : ℝ) ^ (q + 1) * Real.exp (-(2 * (q : ℝ) + 3) * (u - (1 / 2) * Real.log m)) := by
  rw [block_sqrt_exponential_scale hm u]
  have hScale : 2 * m * Real.exp (-2 * u) = 2 * Real.exp (-2 * (u - (1 / 2) * Real.log m)) := by
    rw [mul_assoc, block_length_exponential_scale hm u]
  rw [hScale, mul_pow, ← Real.exp_nat_mul]
  calc
    _ = (2 : ℝ) ^ (q + 1) * (Real.exp (-(u - (1 / 2) * Real.log m)) *
        Real.exp (((q + 1 : ℕ) : ℝ) * (-2 * (u - (1 / 2) * Real.log m)))) := by ring
    _ = _ := by rw [← Real.exp_add]; push_cast; congr 2; ring

theorem block_deep_taylor_exponential_bound {a : ℕ → ℂ} {l n : ℕ} {m A : ℝ}
    (hm : 0 < m) (hA : 0 ≤ A) (hDegree : ((l + n : ℕ) : ℝ) ≤ 2 * m)
    (hPrefix : ∀ k ≤ n, ‖∑ j ∈ range (k + 1), a j‖ ≤ A * Real.sqrt m) (q : ℕ)
    {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4)
    (hSmall : 2 * m * Real.exp (-2 * z.re) ≤ 1 / 2) :
    ‖(Complex.cosh z)⁻¹ * ((shiftedBlockPolynomial a l n).eval (Complex.tanh z) -
      (polynomialTaylorTruncation (shiftedBlockPolynomial a l n) 1 q).eval (Complex.tanh z))‖ ≤
      blockTaylorConstant q * A * Real.exp (-(2 * (q : ℝ) + 3) * (z.re - (1 / 2) * Real.log m)) := by
  refine (complex_sech_block_taylor_error_bound hm (by positivity) hDegree hPrefix q hx hy hSmall).trans_eq ?_
  calc
    _ = (12 * Real.exp 4 * A) * ((Real.sqrt m * Real.exp (-z.re)) *
        (2 * m * Real.exp (-2 * z.re)) ^ (q + 1)) := by ring
    _ = _ := by rw [normalized_taylor_scale_identity hm z.re q]; dsimp only [blockTaylorConstant]; ring

theorem block_deep_geometry_small {m u : ℝ} (hm : 0 < m)
    (hDeep : 1 ≤ u - (1 / 2) * Real.log m) : 2 * m * Real.exp (-2 * u) ≤ 1 / 2 := by
  have he : 2 ≤ Real.exp 1 := by have hh := Real.add_one_le_exp 1; norm_num at hh; exact hh
  have he₂ : 4 ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith only [he]
  have hScale : 2 * m * Real.exp (-2 * u) = 2 * Real.exp (-2 * (u - (1 / 2) * Real.log m)) := by
    rw [mul_assoc, block_length_exponential_scale hm u]
  rw [hScale]
  have hExp := Real.exp_le_exp.mpr (show -2 * (u - (1 / 2) * Real.log m) ≤ -2 by linarith only [hDeep])
  have hBound : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
    rw [Real.exp_neg]
    simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 4) he₂
  nlinarith only [hExp, hBound]

theorem block_shallow_abel_exponential_bound {a : ℕ → ℂ} {l n : ℕ} {m A : ℝ}
    (hm : 0 < m) (hA : 0 ≤ A) (hLow : m ≤ (l : ℝ))
    (hPrefix : ∀ k ≤ n, ‖∑ j ∈ range (k + 1), a j‖ ≤ A * Real.sqrt m)
    {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) :
    ‖(Complex.cosh z)⁻¹ * (shiftedBlockPolynomial a l n).eval (Complex.tanh z)‖ ≤
      18 * A * Real.exp (((1 / 2) * Real.log m - z.re) -
        Real.exp (2 * ((1 / 2) * Real.log m - z.re)) / 4) := by
  have hDecay : Real.exp (-(l : ℝ) * Real.exp (-2 * z.re) / 4) ≤ Real.exp (-m * Real.exp (-2 * z.re) / 4) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [hLow, Real.exp_pos (-2 * z.re)]
  refine (shifted_block_sech_decay (by positivity) hPrefix hx hy).trans ?_
  calc
    _ ≤ 18 * (A * Real.sqrt m) * Real.exp (-z.re) * Real.exp (-m * Real.exp (-2 * z.re) / 4) :=
      mul_le_mul_of_nonneg_left hDecay (by positivity)
    _ = (18 * A) * ((Real.sqrt m * Real.exp (-z.re)) * Real.exp (-(m * Real.exp (-2 * z.re)) / 4)) := by ring
    _ = _ := by
      rw [block_sqrt_exponential_scale hm z.re, block_length_exponential_scale hm z.re, ← Real.exp_add]
      congr 2
      ring_nf

end KacSecondMomentLimitSet
