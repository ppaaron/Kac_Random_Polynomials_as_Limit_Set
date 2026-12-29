import KacFiniteMomentLimitSet.BilateralComplexTail

set_option autoImplicit false

open KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem complex_tanh_strip_power_decay {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) (j : ℕ) :
    ‖Complex.tanh z‖ ^ j ≤ Real.exp (-(j : ℝ) * Real.exp (-2 * z.re) / 4) := by
  have hBase : ‖Complex.tanh z‖ ≤ Real.exp (-(Real.exp (-2 * z.re) / 4)) := by
    have h := Real.add_one_le_exp (-(Real.exp (-2 * z.re) / 4))
    linarith only [h, (complex_tanh_strip_bounds hx hy).1]
  calc
    _ ≤ Real.exp (-(Real.exp (-2 * z.re) / 4)) ^ j := pow_le_pow_left₀ (norm_nonneg _) hBase j
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem complex_tanh_strip_inverse_gap {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) :
    1 / (1 - ‖Complex.tanh z‖) ≤ 4 * Real.exp (2 * z.re) := by
  have hGap : Real.exp (-2 * z.re) / 4 ≤ 1 - ‖Complex.tanh z‖ := by
    linarith only [(complex_tanh_strip_bounds hx hy).1]
  have h := one_div_le_one_div_of_le (by positivity : 0 < Real.exp (-2 * z.re) / 4) hGap
  refine h.trans_eq ?_
  rw [show -2 * z.re = -(2 * z.re) by ring, Real.exp_neg]
  field_simp

theorem complexGaussianDegreeRaw_tail_exponential {G : ℤ → ℝ} {T σ : ℝ}
    (hT : 0 ≤ T) (hσ : |σ| = 1)
    (hNegative : ∀ j : ℕ, |gaussianNegativeCoefficients G j| ≤ T * ((j : ℝ) + 1))
    (n : ℕ) {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) :
    ‖complexGaussianDegreeRaw n G σ z -
      complexNormalizedSection (fun j => σ ^ j * gaussianForwardCoefficients G (n - j)) n z‖ ≤
        32 * T * Real.exp (3 * z.re) * Real.exp (-((n : ℝ) + 1) * Real.exp (-2 * z.re) / 4) := by
  have hGap : 0 < 1 - ‖Complex.tanh z‖ := sub_pos.mpr (complex_tanh_strip_lt_one hx hy)
  have hInv := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (1 - ‖Complex.tanh z‖))
    (complex_tanh_strip_inverse_gap hx hy) 2
  have hPow := complex_tanh_strip_power_decay hx hy (n + 1)
  have hExp : Real.exp (-z.re) * Real.exp (2 * z.re) ^ 2 = Real.exp (3 * z.re) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  apply (complexGaussianDegreeRaw_tail_bound hT hσ hNegative n hx hy).trans
  calc
    _ = 2 * T * Real.exp (-z.re) * ‖Complex.tanh z‖ ^ (n + 1) *
        (1 / (1 - ‖Complex.tanh z‖)) ^ 2 := by field_simp
    _ ≤ 2 * T * Real.exp (-z.re) *
        Real.exp (-((n + 1 : ℕ) : ℝ) * Real.exp (-2 * z.re) / 4) *
        (4 * Real.exp (2 * z.re)) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hPow (by positivity)) hInv
        (sq_nonneg _) (by positivity)
    _ = 32 * T * (Real.exp (-z.re) * Real.exp (2 * z.re) ^ 2) *
        Real.exp (-((n : ℝ) + 1) * Real.exp (-2 * z.re) / 4) := by push_cast; ring
    _ = _ := by rw [hExp]

theorem complexGaussianDegreeRaw_tail_rectangle {G : ℤ → ℝ} {T σ U : ℝ}
    (hT : 0 ≤ T) (hσ : |σ| = 1)
    (hNegative : ∀ j : ℕ, |gaussianNegativeCoefficients G j| ≤ T * ((j : ℝ) + 1))
    (n : ℕ) {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) (hU : z.re ≤ U) :
    ‖complexGaussianDegreeRaw n G σ z -
      complexNormalizedSection (fun j => σ ^ j * gaussianForwardCoefficients G (n - j)) n z‖ ≤
        32 * T * Real.exp (3 * U) * Real.exp (-((n : ℝ) + 1) * Real.exp (-2 * U) / 4) := by
  apply (complexGaussianDegreeRaw_tail_exponential hT hσ hNegative n hx hy).trans
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hU])) (by positivity)
  · apply Real.exp_le_exp.mpr
    have hExp : Real.exp (-2 * U) ≤ Real.exp (-2 * z.re) := Real.exp_le_exp.mpr (by linarith only [hU])
    have h := mul_le_mul_of_nonneg_left hExp (by positivity : 0 ≤ (n : ℝ) + 1)
    linarith only [h]
  · positivity
  · positivity

end KacFiniteMomentLimitSet
