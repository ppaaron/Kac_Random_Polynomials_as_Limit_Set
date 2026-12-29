import KacSecondMomentLimitSet.AmplitudeShallowData
import KacSecondMomentLimitSet.RemainderThresholdCharge
import KacFiniteMomentLimitSet.MicrocellFilterLoss
import KacFiniteMomentLimitSet.ThresholdGoodData
import KacFiniteMomentLimitSet.ThresholdBadMass

set_option autoImplicit false

open Filter Finset KacFiniteMomentLimitSet
open scoped BigOperators Topology

attribute [local instance] Classical.propDecidable

namespace KacSecondMomentLimitSet

def amplitudeFilterAdmissible (L ε : ℝ) (n h : ℕ) (t : ℝ) (ξ : ℕ → ℝ) : Prop :=
  ((amplitudeDataFilter L n h t ξ).card : ℝ) * Real.log (Real.exp 1 + (h : ℝ)) ≤ ε * (h : ℝ) ∧
    highKernelRemainderEnvelope L (finiteOutlierIndices (outlierThreshold L) n ξ) t (h : ℝ) ≤
      Real.exp (-(h : ℝ) / 32)

theorem eventually_amplitude_threshold_bad_mass {L ε B δ : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∀ᶠ H : ℝ in atTop, 2 ≤ H ∧ ∀ (c T : ℝ), 0 < c → 0 ≤ T →
      ∀ (ξ : ℕ → ℝ) (n C : ℕ) (S : Finset (Bool × ℕ)) (w : S → Fin (C + 1)),
      (∀ r : S, w r = 0 ∨ H ≤ ((w r).val : ℝ)) →
      (∑ i ∈ range (n + 1), amplitudeCost L i (ξ i)) ≤ B * T →
      (∑ r ∈ (Finset.univ : Finset S).filter (fun r =>
        ¬amplitudeFilterAdmissible L ε n (w r).val (c / (2 : ℝ) ^ r.val.2) ξ), ((w r).val : ℝ)) ≤ δ * T := by
  filter_upwards [eventually_inadmissible_microcell_filter_budget hε hB (half_pos hδ),
    eventually_small_remainder_threshold_mass hL hB (half_pos hδ)] with H hFilter hRem
  refine ⟨hFilter.1, ?_⟩
  intro c T hc hT ξ n C S w hMin hBudget
  let J := finiteOutlierIndices (outlierThreshold L) n ξ
  let ℓ (i : ℕ) := amplitudeCost L i (ξ i)
  let F := activeThresholdRows S w
  let h (s : Bool × ℕ) := (positiveThresholdHeight S w s : ℝ)
  have hJD : J ⊆ range (n + 1) := Finset.filter_subset _ _
  have hℓ (i : ℕ) (_hi : i ∈ J) : 0 ≤ ℓ i := amplitudeCost_nonnegative hL i (ξ i)
  have hJBudget : (∑ i ∈ J, ℓ i) ≤ B * T :=
    (Finset.sum_le_sum_of_subset_of_nonneg hJD (fun i _hi _hnot => amplitudeCost_nonnegative hL i (ξ i))).trans hBudget
  have hJCard : (J.card : ℝ) ≤ B * T := (outlier_card_le_amplitude_budget hL n ξ).trans hBudget
  have hCeilMin (r : S) : w r = 0 ∨ ⌈H⌉₊ ≤ (w r).val := by
    rcases hMin r with hz | hBig
    · exact Or.inl hz
    · exact Or.inr (Nat.ceil_le.mpr hBig)
  have hHeightMin (s : Bool × ℕ) (hs : s ∈ F) : H ≤ h s := by
    exact (Nat.le_ceil H).trans (Nat.cast_le.mpr
      (positiveThresholdHeight_active_ge_baseline S w (fun _ => ⌈H⌉₊) hCeilMin hs))
  have hFilterMass := hFilter.2 c T hc hT J ℓ F h hℓ hHeightMin hJBudget
  have hRemMass := hRem.2 F h c T J hc hT hHeightMin hJCard
  rw [sum_bad_thresholds_eq_active S w (fun s k => amplitudeFilterAdmissible L ε n k (c / (2 : ℝ) ^ s.2) ξ)]
  let A (s : Bool × ℕ) :=
    ((localHighKernelFilter J ℓ (c / (2 : ℝ) ^ s.2) (h s)).card : ℝ) * Real.log (Real.exp 1 + h s)
  let R (s : Bool × ℕ) := highKernelRemainderEnvelope L J (c / (2 : ℝ) ^ s.2) (h s)
  change (∑ s ∈ F.filter (fun s => ¬amplitudeFilterAdmissible L ε n
    (positiveThresholdHeight S w s) (c / (2 : ℝ) ^ s.2) ξ), h s) ≤ δ * T
  have hEq : F.filter (fun s => ¬amplitudeFilterAdmissible L ε n
      (positiveThresholdHeight S w s) (c / (2 : ℝ) ^ s.2) ξ) =
      F.filter (fun s => ¬(A s ≤ ε * h s ∧ R s ≤ Real.exp (-h s / 32))) := by
    ext s
    simp only [Finset.mem_filter, amplitudeFilterAdmissible, amplitudeDataFilter, A, R, J, ℓ, h]
  rw [hEq]
  have hBadSum : (∑ s ∈ F.filter (fun s => ¬(A s ≤ ε * h s ∧ R s ≤ Real.exp (-h s / 32))), h s) ≤
      (∑ s ∈ F.filter (fun s => ε * h s < A s), h s) +
        ∑ s ∈ F.filter (fun s => Real.exp (-h s / 32) < R s), h s := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro s hs
    have hh : 0 ≤ h s := (show (0 : ℝ) ≤ H by linarith only [hFilter.1]).trans (hHeightMin s hs)
    by_cases hA : A s ≤ ε * h s <;> by_cases hR : R s ≤ Real.exp (-h s / 32)
    · simp only [hA, hR, and_self, not_true_eq_false, if_false, not_lt.mpr hA, not_lt.mpr hR] <;> linarith only [hh]
    · simp only [hA, hR, and_false, not_false_eq_true, if_true, not_lt.mpr hA, if_false, lt_of_not_ge hR]
      <;> linarith only [hh]
    · simp only [hA, hR, false_and, not_false_eq_true, if_true, lt_of_not_ge hA, not_lt.mpr hR, if_false]
      <;> linarith only [hh]
    · simp only [hA, hR, false_and, not_false_eq_true, if_true, lt_of_not_ge hA, lt_of_not_ge hR]
      <;> linarith only [hh]
  have hFilterMass' : (∑ s ∈ F.filter (fun s => ε * h s < A s), h s) ≤ (δ / 2) * T := hFilterMass
  have hRemMass' : (∑ s ∈ F.filter (fun s => Real.exp (-h s / 32) < R s), h s) ≤ (δ / 2) * T := hRemMass
  exact hBadSum.trans ((add_le_add hFilterMass' hRemMass').trans_eq (by ring))

end KacSecondMomentLimitSet
