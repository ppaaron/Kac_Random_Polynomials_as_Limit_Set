import Mathlib

set_option autoImplicit false

namespace KacFiniteMomentLimitSet

theorem high_jet_remainder_tolerance {h : ℝ} (hh : 512 ≤ h) :
    Real.exp (-h / 128) + 2 * Real.exp (-h / 32) ≤ Real.exp (-h / 256) := by
  let x := Real.exp (-h / 256)
  have hx : 0 < x := Real.exp_pos _
  have hExp : (3 : ℝ) ≤ Real.exp (h / 256) := by linarith only [hh, Real.add_one_le_exp (h / 256)]
  have hxThird : x ≤ 1 / 3 := by
    dsimp only [x]
    rw [neg_div, Real.exp_neg]
    simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 3) hExp
  have hxOne : x ≤ 1 := hxThird.trans (by norm_num)
  have hTwo : Real.exp (-h / 128) = x ^ 2 := by
    dsimp only [x]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hEight : Real.exp (-h / 32) = x ^ 8 := by
    dsimp only [x]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hPower : x ^ 8 ≤ x ^ 2 := by
    rw [show (8 : ℕ) = 2 + 6 by norm_num, pow_add]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hx.le hxOne)
  rw [hTwo, hEight]
  change x ^ 2 + 2 * x ^ 8 ≤ x
  nlinarith only [hPower, mul_nonneg hx.le (sub_nonneg.mpr hxThird)]

end KacFiniteMomentLimitSet
