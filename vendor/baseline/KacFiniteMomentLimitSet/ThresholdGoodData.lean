import KacFiniteMomentLimitSet.FrozenShallowData
import KacFiniteMomentLimitSet.LargeScaleOutlierHoles
import KacFiniteMomentLimitSet.ThresholdRowFamily

set_option autoImplicit false

open Finset Set KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

def shallowFilterAdmissible (L ε : ℝ) (n h : ℕ) (t : ℝ) (ξ : ℕ → ℝ) : Prop :=
  ((shallowDataFilter L n h t ξ).card : ℝ) * Real.log (Real.exp 1 + (h : ℝ)) ≤ ε * (h : ℝ)

set_option maxHeartbeats 1600000 in
theorem threshold_admissible_event_subset_good_data
    {L B T ε : ℝ} (hL : 0 < L) (hB : 0 ≤ B) (hT : 4 * B + 18 ≤ T)
    (S : Finset (Bool × ℕ)) (α : Bool → ℕ → ℝ) (n C : ℕ) (t : Bool × ℕ → ℝ)
    (w : S → Fin (C + 1))
    (ht : ∀ s ∈ S, 0 < t s) (hScales : ∀ s ∈ S, T ^ 3 ≤ (2 : ℝ) ^ s.2)
    (hUpper : ∀ s ∈ S, t s * (2 : ℝ) ^ s.2 ≤ 2) :
    {ξ : ℕ → ℝ |
      (∑ i ∈ Finset.range (n + 1), logarithmicOutlierCost L i (ξ i)) ≤ B * T ∧
      (∀ s : S, (w s).val ≤ shallowLogRootCount (fun i => α s.val.1 i * ξ i) n (t s) / 2) ∧
      (∀ s : S, 0 < (w s).val → shallowFilterAdmissible L ε n (w s).val (t s) ξ)} ⊆
      frozenShallowGoodSet L B T ε (activeThresholdRows S w) (fun _ => n) (positiveThresholdHeight S w) t ∩
        ⋂ s ∈ activeThresholdRows S w, {ξ | 2 * positiveThresholdHeight S w s ≤
          shallowLogRootCount (fun i => α s.1 i * ξ i) n (t s)} := by
  classical
  have hActive (s : Bool × ℕ) (hs : s ∈ activeThresholdRows S w) :
      ∃ r : S, r.val = s ∧ 0 < (w r).val ∧ positiveThresholdHeight S w s = (w r).val := by
    have hsS := (Finset.mem_filter.mp hs).1
    have hPos := (Finset.mem_filter.mp hs).2
    have hEq := extendedThreshold_on_subtype S w (⟨s, hsS⟩ : S)
    change extendedThreshold S w s = _ at hEq
    refine ⟨⟨s, hsS⟩, rfl, ?_, ?_⟩
    · simpa only [hEq] using hPos
    · rw [positiveThresholdHeight_on_active S w hs, hEq]
  intro ξ hξ
  let J := finiteOutlierIndices (outlierThreshold L) n ξ
  have hJD : J ⊆ Finset.range (n + 1) := Finset.filter_subset _ _
  have hOut (i : ℕ) (hi : i ∈ J) : outlierThreshold L i < |ξ i| := (Finset.mem_filter.mp hi).2
  have hCard : (J.card : ℝ) ≤ B * T :=
    (outlier_card_le_logarithmic_budget hL ξ J (Finset.range (n + 1)) hJD hOut).trans hξ.1
  constructor
  · apply Set.mem_iInter.mpr
    intro s
    apply Set.mem_iInter.mpr
    intro hs
    obtain ⟨r, rfl, hPos, hVal⟩ := hActive s hs
    refine ⟨hξ.1, ?_, ?_⟩
    · exact large_scale_extra_holes hB hT (ht r r.property) (hScales r r.property) (hUpper r r.property) J hCard
    · change shallowFilterAdmissible L ε n (positiveThresholdHeight S w r) (t r) ξ
      rw [hVal]
      exact hξ.2.2 r hPos
  · apply Set.mem_iInter.mpr
    intro s
    apply Set.mem_iInter.mpr
    intro hs
    obtain ⟨r, rfl, _, hVal⟩ := hActive s hs
    rw [hVal]
    change 2 * (w r).val ≤ shallowLogRootCount (fun i => α r.val.1 i * ξ i) n (t r)
    have hCount : (w r).val ≤ shallowLogRootCount (fun i => α r.val.1 i * ξ i) n (t r) / 2 := hξ.2.1 r
    omega

end KacFiniteMomentLimitSet
