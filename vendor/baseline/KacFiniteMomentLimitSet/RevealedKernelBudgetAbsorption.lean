import KacFiniteMomentLimitSet.LocalizedRemainderAbsorption

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem revealed_kernel_budget_absorption {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) :
    ∃ H A : ℝ, 8 ≤ H ∧ 0 < A ∧ ∀ T v h W U : ℝ,
      0 ≤ T → 0 ≤ v → H ≤ h → A * Real.log (Real.exp 1 + T / (1 + v)) ≤ h →
      W ≤ B * T → U ≤ (L * h ^ 2) * Real.exp (-(h / 8)) / (1 + v) * W →
      U ≤ Real.exp (-(h / 32)) := by
  obtain ⟨H, A, _, hA, hAbs⟩ := localized_remainder_exponential_absorption
    (mul_nonneg hL hB) (by norm_num : (0 : ℝ) < 1 / 8) (2 : ℝ)
  refine ⟨max 8 H, A, le_max_left _ _, hA, ?_⟩
  intro T v h W U hT hv hH hScale hW hU
  have hh : 0 ≤ h := by linarith only [hH, le_max_left (8 : ℝ) H]
  have hNumeric := hAbs T v h hT hv ((le_max_right _ _).trans hH) hScale
  have hc : -(1 / 8 : ℝ) * h = -(h / 8) := by ring
  have hd : -((1 / 8 : ℝ) / 4) * h = -(h / 32) := by ring
  have hNorm : (L * h ^ 2) * Real.exp (-(h / 8)) / (1 + v) * (B * T) =
      (L * B) * (T / (1 + v)) * h ^ (2 : ℝ) * Real.exp (-(1 / 8 : ℝ) * h) := by
    rw [Real.rpow_ofNat, hc]
    ring
  calc
    U ≤ (L * h ^ 2) * Real.exp (-(h / 8)) / (1 + v) * W := hU
    _ ≤ (L * h ^ 2) * Real.exp (-(h / 8)) / (1 + v) * (B * T) :=
      mul_le_mul_of_nonneg_left hW (by positivity)
    _ = _ := hNorm
    _ ≤ _ := by simpa only [Real.rpow_ofNat, hc, hd] using hNumeric

end KacFiniteMomentLimitSet
