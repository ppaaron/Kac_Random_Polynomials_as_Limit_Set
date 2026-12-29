import Mathlib

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem localized_remainder_exponential_absorption {K c : ℝ}
    (hK : 0 ≤ K) (hc : 0 < c) (C : ℝ) :
    ∃ H A : ℝ, 1 ≤ H ∧ 0 < A ∧ ∀ T t h : ℝ, 0 ≤ T → 0 ≤ t → H ≤ h →
      A * Real.log (Real.exp 1 + T / (1 + t)) ≤ h →
      K * (T / (1 + t)) * h ^ C * Real.exp (-c * h) ≤ Real.exp (-(c / 4) * h) := by
  have hLimit := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero C (c / 2) (half_pos hc)).const_mul K
  have hEvent : ∀ᶠ h : ℝ in atTop, K * (h ^ C * Real.exp (-(c / 2) * h)) ≤ 1 := by
    simpa only [mul_zero] using hLimit.eventually (eventually_le_nhds (by norm_num : K * 0 < (1 : ℝ)))
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.mp hEvent
  refine ⟨max 1 H₀, 4 / c, le_max_left _ _, div_pos (by norm_num) hc, ?_⟩
  intro T t h hT ht hH hScale
  let R := T / (1 + t)
  have hR : 0 ≤ R := div_nonneg hT (by linarith only [ht])
  have hh : 0 ≤ h := by linarith only [hH, le_max_left (1 : ℝ) H₀]
  have hPoly : K * h ^ C * Real.exp (-(c / 2) * h) ≤ 1 := by
    simpa only [mul_assoc] using hH₀ h ((le_max_right 1 H₀).trans hH)
  have hLog : Real.log (Real.exp 1 + R) ≤ (c / 4) * h := by
    have hMul := mul_le_mul_of_nonneg_left hScale (show 0 ≤ c / 4 by positivity)
    have hCancel : (c / 4) * ((4 / c) * Real.log (Real.exp 1 + R)) = Real.log (Real.exp 1 + R) := by
      field_simp
    rwa [hCancel] at hMul
  have hExp : R ≤ Real.exp ((c / 4) * h) := by
    calc
      _ ≤ Real.exp 1 + R := le_add_of_nonneg_left (Real.exp_pos _).le
      _ = Real.exp (Real.log (Real.exp 1 + R)) := (Real.exp_log (by positivity)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hLog
  have hRExp : R * Real.exp (-(c / 4) * h) ≤ 1 := by
    have hMul := mul_le_mul_of_nonneg_right hExp (Real.exp_pos (-(c / 4) * h)).le
    rw [← Real.exp_add, show (c / 4) * h + -(c / 4) * h = 0 by ring, Real.exp_zero] at hMul
    exact hMul
  have hSplit : Real.exp (-c * h) = Real.exp (-(c / 2) * h) *
      Real.exp (-(c / 4) * h) * Real.exp (-(c / 4) * h) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    _ = (K * h ^ C * Real.exp (-(c / 2) * h)) * (R * Real.exp (-(c / 4) * h)) *
        Real.exp (-(c / 4) * h) := by rw [hSplit]; dsimp only [R]; ring
    _ ≤ 1 * 1 * Real.exp (-(c / 4) * h) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hPoly hRExp (mul_nonneg hR (Real.exp_pos _).le) zero_le_one)
        (Real.exp_pos _).le
    _ = _ := by rw [one_mul, one_mul]

end KacFiniteMomentLimitSet
