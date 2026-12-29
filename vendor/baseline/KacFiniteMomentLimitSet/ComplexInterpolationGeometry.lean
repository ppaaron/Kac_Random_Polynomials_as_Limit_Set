import Mathlib

set_option autoImplicit false

namespace KacFiniteMomentLimitSet

theorem complex_interpolation_scaled_parameters {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 0 < x)
    {z : ℂ} (hz : ‖z - (x : ℂ)‖ ≤ x / 20) :
    3 * (k : ℝ) ≤ ((z - (4 * x / 5 : ℝ)) / (x / (20 * (k : ℝ)) : ℝ)).re ∧
      ‖(z - (4 * x / 5 : ℝ)) / (x / (20 * (k : ℝ)) : ℝ)‖ ≤ 5 * (k : ℝ) := by
  have hk₀ : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hb : 0 < x / (20 * (k : ℝ)) := by positivity
  have hReal : x - x / 20 ≤ z.re := by
    have h := (Complex.abs_re_le_norm (z - (x : ℂ))).trans hz
    simp only [Complex.sub_re, Complex.ofReal_re] at h
    have hLower := (abs_le.mp h).1
    linarith only [hLower]
  have hNumerator : ‖z - (4 * x / 5 : ℝ)‖ ≤ x / 4 := by
    have hEq : z - (4 * x / 5 : ℝ) = (z - (x : ℂ)) + ((x / 5 : ℝ) : ℂ) := by push_cast; ring
    rw [hEq]
    have h := norm_add_le (z - (x : ℂ)) ((x / 5 : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < x / 5)] at h
    linarith only [h, hz]
  have hRe : ((z - (4 * x / 5 : ℝ)) / (x / (20 * (k : ℝ)) : ℝ)).re =
      (z.re - 4 * x / 5) / (x / (20 * (k : ℝ))) := by
    simp only [Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]
  constructor
  · rw [hRe]
    apply (le_div_iff₀ hb).mpr
    have hFactor : (3 * (k : ℝ)) * (x / (20 * (k : ℝ))) = 3 * x / 20 := by field_simp
    rw [hFactor]
    linarith only [hReal]
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
    apply (div_le_iff₀ hb).mpr
    have hFactor : (5 * (k : ℝ)) * (x / (20 * (k : ℝ))) = x / 4 := by field_simp <;> ring
    rw [hFactor]
    exact hNumerator

end KacFiniteMomentLimitSet
