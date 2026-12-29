import KacFiniteMomentLimitSet.ThresholdBadMass
import KacFiniteMomentLimitSet.ThresholdGoodData
import KacFiniteMomentLimitSet.MicrocellFilterLoss

set_option autoImplicit false

open Filter Finset
open scoped Topology BigOperators

attribute [local instance] Classical.propDecidable

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 2200000 in
theorem eventually_actual_threshold_bad_mass {ε B δ : ℝ}
    (hε : 0 < ε) (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∀ᶠ H : ℝ in atTop, 2 ≤ H ∧ ∀ (L c T : ℝ), 0 < L → 0 < c → 0 ≤ T →
      ∀ (ξ : ℕ → ℝ) (n C : ℕ) (S : Finset (Bool × ℕ)) (w : S → Fin (C + 1)),
      (∀ r : S, w r = 0 ∨ H ≤ ((w r).val : ℝ)) →
      (∑ i ∈ Finset.range (n + 1), logarithmicOutlierCost L i (ξ i)) ≤ B * T →
      (∑ r ∈ (Finset.univ : Finset S).filter (fun r =>
        ¬shallowFilterAdmissible L ε n (w r).val (c / (2 : ℝ) ^ r.val.2) ξ), ((w r).val : ℝ)) ≤ δ * T := by
  filter_upwards [eventually_inadmissible_microcell_filter_budget hε hB hδ] with H hH
  refine ⟨hH.1, ?_⟩
  intro L c T hL hc hT ξ n C S w hMin hBudget
  let J := finiteOutlierIndices (outlierThreshold L) n ξ
  let ℓ (i : ℕ) := logarithmicOutlierCost L i (ξ i)
  let F := activeThresholdRows S w
  let h (s : Bool × ℕ) := (positiveThresholdHeight S w s : ℝ)
  have hJD : J ⊆ Finset.range (n + 1) := Finset.filter_subset _ _
  have hℓ (i : ℕ) (_ : i ∈ J) : 0 ≤ ℓ i := logarithmicOutlierCost_nonnegative hL i (ξ i)
  have hJbudget : (∑ i ∈ J, ℓ i) ≤ B * T :=
    (Finset.sum_le_sum_of_subset_of_nonneg hJD (fun i _ _ => logarithmicOutlierCost_nonnegative hL i (ξ i))).trans hBudget
  have hCeilMin (r : S) : w r = 0 ∨ ⌈H⌉₊ ≤ (w r).val := by
    rcases hMin r with hz | hBig
    · exact Or.inl hz
    · exact Or.inr (Nat.ceil_le.mpr hBig)
  have hHeightMin (s : Bool × ℕ) (hs : s ∈ F) : H ≤ h s := by
    exact (Nat.le_ceil H).trans (Nat.cast_le.mpr
      (positiveThresholdHeight_active_ge_baseline S w (fun _ => ⌈H⌉₊) hCeilMin hs))
  have hLoss := hH.2 c T hc hT J ℓ F h hℓ hHeightMin hJbudget
  rw [sum_bad_thresholds_eq_active S w (fun s k => shallowFilterAdmissible L ε n k (c / (2 : ℝ) ^ s.2) ξ)]
  simpa only [shallowFilterAdmissible, shallowDataFilter, not_le, F, h, J, ℓ] using hLoss

end KacFiniteMomentLimitSet
