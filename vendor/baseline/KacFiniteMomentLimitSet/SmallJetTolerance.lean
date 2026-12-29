import Mathlib

set_option autoImplicit false

namespace KacFiniteMomentLimitSet

theorem small_jet_prefix_tolerance {h : ℝ} (hh : 512 ≤ h) :
    Real.exp (-(1 / 256 : ℝ) * h) + (1 / 8) * Real.exp (-(1 / 512 : ℝ) * h) ≤
      Real.exp (-(1 / 512 : ℝ) * h) := by
  let x := Real.exp (-(1 / 512 : ℝ) * h)
  have hx : 0 < x := Real.exp_pos _
  have hExpOne : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  have hxHalf : x ≤ 1 / 2 := by
    calc
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by nlinarith only [hh])
      _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hExpOne
      _ = _ := by norm_num
  have hSquare : Real.exp (-(1 / 256 : ℝ) * h) = x ^ 2 := by
    dsimp only [x]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hSquare]
  change x ^ 2 + (1 / 8) * x ≤ x
  nlinarith only [mul_nonneg hx.le (sub_nonneg.mpr hxHalf)]

end KacFiniteMomentLimitSet
