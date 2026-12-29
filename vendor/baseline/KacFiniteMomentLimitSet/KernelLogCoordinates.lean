import KacFiniteMomentLimitSet.LocalizedRemainderBudget

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem kernel_log_distance_identity {t H : ℝ} (ht : 0 < t) (hH : 0 < H) (i : ℕ) :
    Real.log (t * ((i : ℝ) + 1) / H) = Real.log ((i : ℝ) + 1) - Real.log (H / t) := by
  have hi : 0 < (i : ℝ) + 1 := by positivity
  rw [Real.log_div (mul_pos ht hi).ne' hH.ne', Real.log_mul ht.ne' hi.ne', Real.log_div hH.ne' ht.ne']
  ring

theorem log_localized_remainder_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Finset ℕ) (a : ℕ → ℝ) (V : ℕ → E) (ℓ : ℕ → ℝ)
    {L H t : ℝ} (hL : 0 ≤ L) (hH : 8 ≤ H) (ht : 0 < t) (htOne : t ≤ 1)
    (hAmp : ∀ i ∈ J, |a i| ≤ L * Real.sqrt ((i : ℝ) + 1) * Real.exp (ℓ i))
    (hKernel : ∀ i ∈ J, Real.sqrt ((i : ℝ) + 1) * ‖V i‖ ≤
      (2 * (H + 1)) * Real.exp (-(H / 4) * (1 + |Real.log (t * ((i : ℝ) + 1) / H)|)))
    (hRemoved : ∀ i ∈ J, ℓ i ≤ (H / 8) * (1 + |Real.log (t * ((i : ℝ) + 1) / H)|)) :
    ‖∑ i ∈ J, a i • V i‖ ≤ (L * H ^ 2) * Real.exp (-(H / 8)) / (1 + Real.log (H / t)) *
      (∑ i ∈ J, (1 + Real.log ((i : ℝ) + 1))) := by
  have hHPos : 0 < H := by linarith only [hH]
  have hCenter : 0 ≤ Real.log (H / t) := Real.log_nonneg ((one_le_div ht).mpr (by linarith only [hH, htOne]))
  have hPoly : 2 * (H + 1) ≤ H ^ 2 := by
    have h := mul_nonneg (show 0 ≤ H - 3 by linarith only [hH]) (show 0 ≤ H + 1 by linarith only [hH])
    nlinarith only [h]
  have hc : -(1 / 4 : ℝ) * H = -(H / 4) := by ring
  have hd : ((1 / 4 : ℝ) / 2) * H = H / 8 := by ring
  have hResult := localized_filtered_outlier_remainder J a V
    (fun i => Real.sqrt ((i : ℝ) + 1)) ℓ (fun i => Real.log ((i : ℝ) + 1))
    (c := 1 / 4) (C := 2) hL hHPos.le (by linarith only [hH]) hCenter
    (fun i _ => Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) i]))
    (fun _ _ => Real.sqrt_nonneg _) hAmp
    (fun i hi => by
      have h := (hKernel i hi).trans (mul_le_mul_of_nonneg_right hPoly (Real.exp_pos _).le)
      simpa only [Real.rpow_ofNat, kernel_log_distance_identity ht hHPos, hc] using h)
    (fun i hi => by simpa only [kernel_log_distance_identity ht hHPos, hd] using hRemoved i hi)
  simpa only [Real.rpow_ofNat, hd] using hResult

end KacFiniteMomentLimitSet
