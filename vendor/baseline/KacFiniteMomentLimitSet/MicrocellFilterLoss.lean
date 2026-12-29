import KacFiniteMomentLimitSet.MicrocellFilterCharging
import KacFiniteMomentLimitSet.LocalFilterBudgetLimit

set_option autoImplicit false

open Filter Finset
open scoped Topology BigOperators

namespace KacFiniteMomentLimitSet

theorem inadmissible_microcell_filter_threshold_sum
    (J : Finset ℕ) (ℓ : ℕ → ℝ) (F : Finset (Bool × ℕ)) (h : Bool × ℕ → ℝ)
    {c H ε : ℝ} (hc : 0 < c) (hH : 2 ≤ H) (hε : 0 < ε)
    (hℓ : ∀ i ∈ J, 0 ≤ ℓ i) (hMin : ∀ r ∈ F, H ≤ h r) :
    (∑ r ∈ F.filter (fun r => ε * h r <
      ((localHighKernelFilter J ℓ (c / (2 : ℝ) ^ r.2) (h r)).card : ℝ) * Real.log (Real.exp 1 + h r)), h r) ≤
      (localFilterCostConstant (1 / 8) / ε) * Real.log (Real.exp 1 + H) / H * (∑ i ∈ J, ℓ i) := by
  classical
  let B := F.filter (fun r => ε * h r <
    ((localHighKernelFilter J ℓ (c / (2 : ℝ) ^ r.2) (h r)).card : ℝ) * Real.log (Real.exp 1 + h r))
  have hNonneg (r : Bool × ℕ) (hr : r ∈ F) :
      0 ≤ ((localHighKernelFilter J ℓ (c / (2 : ℝ) ^ r.2) (h r)).card : ℝ) * Real.log (Real.exp 1 + h r) := by
    apply mul_nonneg (Nat.cast_nonneg _)
    exact Real.log_nonneg (by linarith only [hH, hMin r hr, Real.exp_pos (1 : ℝ)])
  have hCost : ε * (∑ r ∈ B, h r) ≤
      localFilterCostConstant (1 / 8) * Real.log (Real.exp 1 + H) / H * (∑ i ∈ J, ℓ i) := by
    calc
      _ = ∑ r ∈ B, ε * h r := Finset.mul_sum _ _ _
      _ ≤ ∑ r ∈ B, ((localHighKernelFilter J ℓ (c / (2 : ℝ) ^ r.2) (h r)).card : ℝ) *
          Real.log (Real.exp 1 + h r) := Finset.sum_le_sum (fun r hr => (Finset.mem_filter.mp hr).2.le)
      _ ≤ ∑ r ∈ F, ((localHighKernelFilter J ℓ (c / (2 : ℝ) ^ r.2) (h r)).card : ℝ) *
          Real.log (Real.exp 1 + h r) := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun r hr _ => hNonneg r hr)
      _ ≤ _ := microcell_high_filter_total_cost J ℓ F h hc hH hℓ hMin
  have hCost' : (∑ r ∈ B, h r) * ε ≤
      localFilterCostConstant (1 / 8) * Real.log (Real.exp 1 + H) / H * (∑ i ∈ J, ℓ i) := by
    simpa only [mul_comm ε] using hCost
  exact ((le_div_iff₀ hε).mpr hCost').trans_eq (by ring)

theorem eventually_inadmissible_microcell_filter_budget {ε B δ : ℝ}
    (hε : 0 < ε) (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∀ᶠ H : ℝ in atTop, 2 ≤ H ∧ ∀ (c T : ℝ), 0 < c → 0 ≤ T →
      ∀ (J : Finset ℕ) (ℓ : ℕ → ℝ) (F : Finset (Bool × ℕ)) (h : Bool × ℕ → ℝ),
      (∀ i ∈ J, 0 ≤ ℓ i) → (∀ r ∈ F, H ≤ h r) → (∑ i ∈ J, ℓ i) ≤ B * T →
      (∑ r ∈ F.filter (fun r => ε * h r <
        ((localHighKernelFilter J ℓ (c / (2 : ℝ) ^ r.2) (h r)).card : ℝ) * Real.log (Real.exp 1 + h r)), h r) ≤ δ * T := by
  let K := (localFilterCostConstant (1 / 8) / ε) * B
  have hLimit := tendsto_log_exp_one_add_div_atTop.const_mul K
  have hSmall : ∀ᶠ H : ℝ in atTop, K * (Real.log (Real.exp 1 + H) / H) ≤ δ := by
    simpa only [mul_zero] using hLimit.eventually (eventually_le_nhds (by simpa only [mul_zero] using hδ))
  filter_upwards [hSmall, eventually_ge_atTop (2 : ℝ)] with H hSmall hH
  refine ⟨hH, ?_⟩
  intro c T hc hT J ℓ F h hℓ hMin hBudget
  have hCoefficient : 0 ≤ (localFilterCostConstant (1 / 8) / ε) * Real.log (Real.exp 1 + H) / H := by
    have hConst := localFilterCostConstant_pos (by norm_num : (0 : ℝ) < 1 / 8)
    have hLog : 0 ≤ Real.log (Real.exp 1 + H) := Real.log_nonneg
      (by linarith only [hH, Real.exp_pos (1 : ℝ)])
    positivity
  calc
    _ ≤ (localFilterCostConstant (1 / 8) / ε) * Real.log (Real.exp 1 + H) / H * (∑ i ∈ J, ℓ i) :=
      inadmissible_microcell_filter_threshold_sum J ℓ F h hc hH hε hℓ hMin
    _ ≤ (localFilterCostConstant (1 / 8) / ε) * Real.log (Real.exp 1 + H) / H * (B * T) :=
      mul_le_mul_of_nonneg_left hBudget hCoefficient
    _ = (K * (Real.log (Real.exp 1 + H) / H)) * T := by dsimp only [K]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hSmall hT

end KacFiniteMomentLimitSet
