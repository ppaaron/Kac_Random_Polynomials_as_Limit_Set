import Mathlib

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

noncomputable def shortCellSampleNumber (A κ T : ℝ) : ℕ := ⌈A * T ^ (1 - κ)⌉₊

theorem shortCellSampleNumber_bounds {A κ T : ℝ} (hA : 0 < A) (hκ : κ ≤ 1) (hT : 1 ≤ T) :
    1 ≤ shortCellSampleNumber A κ T ∧
      A * T ^ (1 - κ) ≤ (shortCellSampleNumber A κ T : ℝ) ∧
      (shortCellSampleNumber A κ T : ℝ) ≤ (A + 1) * T ^ (1 - κ) := by
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hPow : 1 ≤ T ^ (1 - κ) := Real.one_le_rpow hT (sub_nonneg.mpr hκ)
  have hPos : 0 < A * T ^ (1 - κ) := mul_pos hA (Real.rpow_pos_of_pos hT₀ _)
  refine ⟨Nat.one_le_ceil_iff.mpr hPos, Nat.le_ceil _, ?_⟩
  have hCeil := Nat.ceil_lt_add_one hPos.le
  change (⌈A * T ^ (1 - κ)⌉₊ : ℝ) ≤ _
  linarith only [hCeil, hPow]

theorem shortCellSampleNumber_power_lower {A κ T : ℝ} (hA : 0 < A) (hκ : κ ≤ 1) (hT : 1 ≤ T) :
    A * T ≤ (shortCellSampleNumber A κ T : ℝ) * T ^ κ := by
  have h := mul_le_mul_of_nonneg_right (shortCellSampleNumber_bounds hA hκ hT).2.1
    (Real.rpow_nonneg (zero_le_one.trans hT) κ)
  rwa [mul_assoc, ← Real.rpow_add (zero_lt_one.trans_le hT), sub_add_cancel, Real.rpow_one] at h

theorem eventually_rpow_below_linear {p η : ℝ} (hp : p < 1) (hη : 0 < η) (C : ℝ) :
    ∀ᶠ T : ℝ in atTop, C * T ^ p ≤ η * T := by
  have hGrowth := (tendsto_rpow_atTop (by linarith only [hp] : 0 < 1 - p)).eventually
    (eventually_ge_atTop (C / η))
  filter_upwards [hGrowth, eventually_gt_atTop (0 : ℝ)] with T hGrowth hT
  have hCoefficient : C ≤ η * T ^ (1 - p) := by
    simpa only [mul_comm] using (div_le_iff₀ hη).mp hGrowth
  have h := mul_le_mul_of_nonneg_right hCoefficient (Real.rpow_nonneg hT.le p)
  rwa [mul_assoc, ← Real.rpow_add hT, sub_add_cancel, Real.rpow_one] at h

theorem eventually_shortCellSampleNumber_square_budget {A κ η : ℝ}
    (hA : 0 < A) (hκ : 1 / 2 < κ) (hκ₁ : κ < 1) (hη : 0 < η) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ T : ℝ in atTop, C * (shortCellSampleNumber A κ T : ℝ) ^ 2 ≤ η * T := by
  have hSmall := eventually_rpow_below_linear (p := (1 - κ) * 2) (by linarith only [hκ]) hη
    (C * (A + 1) ^ 2)
  filter_upwards [hSmall, eventually_ge_atTop (1 : ℝ)] with T hSmall hT
  have hS := (shortCellSampleNumber_bounds hA hκ₁.le hT).2.2
  have hSquare := pow_le_pow_left₀ (Nat.cast_nonneg _) hS 2
  have hPower : (T ^ (1 - κ)) ^ 2 = T ^ ((1 - κ) * 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hT)]
    norm_num
  rw [mul_pow, hPower] at hSquare
  have hMul := mul_le_mul_of_nonneg_left hSquare hC
  exact hMul.trans (by simpa only [mul_assoc] using hSmall)

end KacFiniteMomentLimitSet
