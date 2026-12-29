import Mathlib

set_option autoImplicit false

open MeasureTheory

namespace KacFiniteMomentLimitSet

set_option backward.isDefEq.respectTransparency false in
theorem spectral_grid_exponential_integral {b : ℝ} (hb : 0 < b) (i j : ℕ) :
    (∫ freq : ℝ in -Real.pi / b..Real.pi / b,
      Complex.exp (Complex.I * ((b * freq * ((i : ℝ) - (j : ℝ)) : ℝ) : ℂ))) =
      if i = j then ((2 * Real.pi / b : ℝ) : ℂ) else 0 := by
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  by_cases hij : i = j
  · subst j
    simp only [sub_self, mul_zero, Complex.ofReal_zero, Complex.exp_zero, if_pos rfl,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast
    ring
  rw [if_neg hij]
  let c : ℂ := Complex.I * ((b * ((i : ℝ) - (j : ℝ)) : ℝ) : ℂ)
  have hDiff : (i : ℝ) - (j : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero hb.ne' hDiff))
  have hPoint (freq : ℝ) :
      Complex.exp (Complex.I * ((b * freq * ((i : ℝ) - (j : ℝ)) : ℝ) : ℂ)) = Complex.exp (c * (freq : ℂ)) := by
    congr 1
    dsimp only [c]
    push_cast
    ring
  simp_rw [hPoint]
  rw [integral_exp_mul_complex hc]
  have hArgument : c * ((Real.pi / b : ℝ) : ℂ) = c * ((-Real.pi / b : ℝ) : ℂ) +
      (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    dsimp only [c]
    push_cast
    field_simp
    <;> ring
  rw [hArgument, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

end KacFiniteMomentLimitSet
