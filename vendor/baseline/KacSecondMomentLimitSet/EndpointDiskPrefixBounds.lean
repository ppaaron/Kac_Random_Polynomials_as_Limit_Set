import KacSecondMomentLimitSet.ComplexUniformAbel

set_option autoImplicit false

open Finset Metric KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem endpoint_disk_norm_geometry {m a b : ℝ} (hm : 0 < m) (ha : 0 ≤ a) (ham : a ≤ m)
    {z : ℂ} (hz : z ∈ closedBall (((1 - a / m : ℝ) : ℂ)) (b / m)) :
    ‖z‖ ≤ 1 + (b - a) / m ∧ ‖1 - z‖ ≤ (a + b) / m := by
  let c : ℂ := ((1 - a / m : ℝ) : ℂ)
  have hRadius : ‖z - c‖ ≤ b / m := mem_closedBall_iff_norm.mp hz
  have hCenter : ‖c‖ = 1 - a / m := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact sub_nonneg.mpr ((div_le_one hm).mpr ham)
  have hOneSub : (1 : ℂ) - c = ((a / m : ℝ) : ℂ) := by dsimp only [c]; push_cast; ring
  have hOneSubNorm : ‖(1 : ℂ) - c‖ = a / m := by
    rw [hOneSub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ha hm.le)]
  have hNorm := norm_add_le (z - c) c
  rw [sub_add_cancel, hCenter] at hNorm
  have hNear := norm_add_le ((1 : ℂ) - c) (c - z)
  rw [sub_add_sub_cancel, hOneSubNorm, norm_sub_rev c z] at hNear
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ b / m + (1 - a / m) := hNorm.trans (add_le_add hRadius le_rfl)
      _ = _ := by ring
  · calc
      _ ≤ a / m + b / m := hNear.trans (add_le_add le_rfl hRadius)
      _ = _ := by ring

theorem ordinary_endpoint_disk_prefix_bound {coeff : ℕ → ℂ} {n : ℕ} {m H : ℝ}
    (hm : 2 ≤ m) (hH : 0 ≤ H)
    (hPrefix : ∀ k ≤ n, ‖∑ j ∈ range (k + 1), coeff j‖ ≤ H)
    {z : ℂ} (hz : z ∈ closedBall (((1 - 2 / m : ℝ) : ℂ)) ((3 / 2) / m)) :
    ‖∑ j ∈ range (n + 1), coeff j * z ^ j‖ ≤ 8 * H := by
  have hmPos : 0 < m := by linarith only [hm]
  have hGeometry := endpoint_disk_norm_geometry hmPos (by norm_num : (0 : ℝ) ≤ 2) hm hz
  norm_num [div_eq_mul_inv] at hGeometry
  have hGap : (1 / 2 : ℝ) / m ≤ 1 - ‖z‖ := by
    simp only [div_eq_mul_inv]
    linarith only [hGeometry.1]
  have hInside : ‖z‖ < 1 := by
    have hh : (0 : ℝ) < (1 / 2) / m := by positivity
    linarith only [hGap, hh]
  have hSector : ‖1 - z‖ ≤ 7 * (1 - ‖z‖) := by
    simp only [div_eq_mul_inv] at hGap
    nlinarith only [hGap, hGeometry.2]
  have hPrefix' (k : ℕ) (hk : k ≤ n) : ‖∑ j ∈ range (k + 1), coeff j‖ ≤ 0 * Real.sqrt ((k : ℝ) + 1) + H := by
    simpa only [zero_mul, zero_add] using hPrefix k hk
  simpa only [zero_div, zero_add, add_zero, show (7 : ℝ) + 1 = 8 from by norm_num] using
    complex_abel_sqrt_prefix_bound hInside (by norm_num : (0 : ℝ) ≤ 0) hH (by norm_num : (0 : ℝ) ≤ 7) hSector hPrefix'

theorem terminal_endpoint_disk_prefix_bound {coeff : ℕ → ℂ} {n : ℕ} {m H : ℝ}
    (hm : 1 ≤ m) (hH : 0 ≤ H) (hn : (n : ℝ) ≤ 2 * m)
    (hPrefix : ∀ k ≤ n, ‖∑ j ∈ range (k + 1), coeff j‖ ≤ H)
    {z : ℂ} (hz : z ∈ closedBall (((1 - 1 / m : ℝ) : ℂ)) ((3 / 2) / m)) :
    ‖∑ j ∈ range (n + 1), coeff j * z ^ j‖ ≤ 6 * Real.exp 1 * H := by
  have hmPos : 0 < m := zero_lt_one.trans_le hm
  have hGeometry := endpoint_disk_norm_geometry hmPos (by norm_num : (0 : ℝ) ≤ 1) hm hz
  norm_num [div_eq_mul_inv] at hGeometry
  have hNorm : ‖z‖ ≤ Real.exp ((1 / 2) / m) := by
    have hh := Real.add_one_le_exp ((1 / 2) / m)
    have hNormBase : ‖z‖ ≤ 1 + (1 / 2) / m := by simpa only [div_eq_mul_inv] using hGeometry.1
    linarith only [hh, hNormBase]
  have hPower (k : ℕ) (hk : k ≤ n) : ‖z‖ ^ k ≤ Real.exp 1 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) hNorm k).trans
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hkBound : (k : ℝ) ≤ 2 * m := (Nat.cast_le.mpr hk).trans hn
    have hh : ((k : ℝ) * (1 / 2)) / m ≤ 1 :=
      (div_le_one hmPos).mpr (show (k : ℝ) * (1 / 2) ≤ m by linarith only [hkBound])
    simpa only [mul_div_assoc] using hh
  have hNear : ‖1 - z‖ ≤ (5 / 2) / m := by
    simp only [div_eq_mul_inv]
    nlinarith only [hGeometry.2]
  have hBudget : ((5 / 2) / m) * (n : ℝ) ≤ 5 := by
    have hh : ((5 / 2) * (n : ℝ)) / m ≤ 5 :=
      (div_le_iff₀ hmPos).mpr (show (5 / 2) * (n : ℝ) ≤ 5 * m by linarith only [hn])
    simpa only [div_mul_eq_mul_div] using hh
  have hBound := complex_abel_uniform_prefix_bound hH (Real.exp_pos 1).le (by positivity : (0 : ℝ) ≤ (5 / 2) / m)
    hPrefix hPower hNear
  have hFactor := mul_le_mul_of_nonneg_right (show 1 + ((5 / 2) / m) * (n : ℝ) ≤ 6 by linarith only [hBudget])
    (mul_nonneg hH (Real.exp_pos 1).le)
  exact hBound.trans (by nlinarith only [hFactor])

end KacSecondMomentLimitSet
