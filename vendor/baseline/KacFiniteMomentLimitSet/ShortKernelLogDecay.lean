import Mathlib

set_option autoImplicit false

namespace KacFiniteMomentLimitSet

theorem exp_two_le_eight : Real.exp 2 ≤ 8 := by
  have h := Real.exp_one_lt_d9
  have hPos := Real.exp_pos (1 : ℝ)
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith only [h, hPos]

theorem one_fourth_pow_le_exp_neg (h : ℕ) : (1 / 4 : ℝ) ^ h ≤ Real.exp (-(h : ℝ)) := by
  have hExp : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    have hBound : Real.exp 1 ≤ 4 := by linarith only [Real.exp_one_lt_d9]
    simpa only [one_div] using (inv_le_inv₀ (by norm_num : (0 : ℝ) < 4) (Real.exp_pos 1)).mpr hBound
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hExp h
  simpa only [← Real.exp_nat_mul, mul_neg, mul_one] using h

theorem one_half_pow_le_exp_neg_half (h : ℕ) : (1 / 2 : ℝ) ^ h ≤ Real.exp (-(h : ℝ) / 2) := by
  have hHalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    apply (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).mp
    rw [← Real.exp_nat_mul]
    norm_num
    linarith only [Real.exp_one_lt_d9]
  have hBase : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    rw [Real.exp_neg]
    simpa only [one_div] using (inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) (Real.exp_pos _)).mpr hHalf
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hBase h
  rw [← Real.exp_nat_mul] at h
  convert h using 1 <;> congr 1 <;> ring

theorem short_kernel_high_log_decay {h : ℕ} {θ t u x U : ℝ}
    (hh : 1 ≤ (h : ℝ)) (hθ : θ ≤ 1 / 8) (ht : t ≤ 1) (hx : 1 ≤ x)
    (hLink : (h : ℝ) * x = u + t)
    (hBound : U ≤ 2 * Real.exp (θ * (h : ℝ)) * (1 / 4 : ℝ) ^ h * Real.exp (-u / 4)) :
    U ≤ 2 * Real.exp (-((h : ℝ) / 4) * (1 + |Real.log x|)) := by
  have hh₀ : 0 ≤ (h : ℝ) := Nat.cast_nonneg h
  have hxPos : 0 < x := zero_lt_one.trans_le hx
  have hLog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hLogBound := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hxPos) hh₀
  have hθH := mul_le_mul_of_nonneg_right hθ hh₀
  have hExponent : θ * (h : ℝ) - (h : ℝ) - u / 4 ≤ -((h : ℝ) / 4) * (1 + |Real.log x|) := by
    rw [abs_of_nonneg hLog]
    nlinarith only [hLink, hLogBound, hθH, ht.trans hh]
  calc
    U ≤ 2 * Real.exp (θ * (h : ℝ)) * (1 / 4 : ℝ) ^ h * Real.exp (-u / 4) := hBound
    _ ≤ 2 * Real.exp (θ * (h : ℝ)) * Real.exp (-(h : ℝ)) * Real.exp (-u / 4) := by
      gcongr
      exact one_fourth_pow_le_exp_neg h
    _ = 2 * Real.exp (θ * (h : ℝ) - (h : ℝ) - u / 4) := by
      rw [mul_assoc 2, ← Real.exp_add, mul_assoc 2, ← Real.exp_add]
      congr 1
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExponent) (by norm_num)

theorem short_kernel_low_log_decay {h : ℕ} {θ x U : ℝ}
    (hθ : θ ≤ 1 / 8) (hx : 0 < x) (hxOne : x ≤ 1)
    (hBound : U ≤ Real.sqrt (2 * (h : ℝ)) * Real.exp (θ * (h : ℝ)) * Real.exp ((h : ℝ) / 8) *
      (Real.exp 1 / 16) ^ h * x ^ h) :
    U ≤ Real.sqrt (2 * (h : ℝ)) * Real.exp (-((h : ℝ) / 4) * (1 + |Real.log x|)) := by
  have hBase : Real.exp (θ + 1 / 8) * (Real.exp 1 / 16) ≤ (1 / 2 : ℝ) := by
    rw [← mul_div_assoc, ← Real.exp_add]
    have h := (Real.exp_le_exp.mpr (show θ + 1 / 8 + 1 ≤ (2 : ℝ) by linarith only [hθ])).trans exp_two_le_eight
    linarith only [h]
  have hExpEq : Real.exp (θ * (h : ℝ)) * Real.exp ((h : ℝ) / 8) = (Real.exp (θ + 1 / 8)) ^ h := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    ring
  have hXExp : x ^ h = Real.exp ((h : ℝ) * Real.log x) := by rw [Real.exp_nat_mul, Real.exp_log hx]
  have hLog : Real.log x ≤ 0 := Real.log_nonpos hx.le hxOne
  have hLogH := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg h) hLog
  have hExponent : -(h : ℝ) / 2 + (h : ℝ) * Real.log x ≤ -((h : ℝ) / 4) * (1 + |Real.log x|) := by
    rw [abs_of_nonpos hLog]
    nlinarith only [Nat.cast_nonneg (α := ℝ) h, hLogH]
  calc
    U ≤ Real.sqrt (2 * (h : ℝ)) * Real.exp (θ * (h : ℝ)) * Real.exp ((h : ℝ) / 8) *
        (Real.exp 1 / 16) ^ h * x ^ h := hBound
    _ = Real.sqrt (2 * (h : ℝ)) * (Real.exp (θ + 1 / 8) * (Real.exp 1 / 16)) ^ h * x ^ h := by
      rw [mul_pow, ← hExpEq]
      ring
    _ ≤ Real.sqrt (2 * (h : ℝ)) * (1 / 2 : ℝ) ^ h * x ^ h := by
      gcongr
    _ ≤ Real.sqrt (2 * (h : ℝ)) * Real.exp (-(h : ℝ) / 2) * x ^ h := by
      gcongr
      exact one_half_pow_le_exp_neg_half h
    _ = Real.sqrt (2 * (h : ℝ)) * Real.exp (-(h : ℝ) / 2 + (h : ℝ) * Real.log x) := by
      rw [hXExp, mul_assoc, ← Real.exp_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExponent) (Real.sqrt_nonneg _)

end KacFiniteMomentLimitSet
