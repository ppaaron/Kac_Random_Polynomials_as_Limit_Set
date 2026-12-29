import KacFiniteMomentLimitSet.MaskedSmallSupport

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset

namespace KacFiniteMomentLimitSet

theorem exists_free_prefix_subset (E : Finset ℕ) (k V : ℕ) (hE : E.card ≤ k) :
    ∃ D : Finset ℕ, D ⊆ Finset.range (k + V) \ E ∧ D.card = V := by
  have hInter : (E ∩ Finset.range (k + V)).card ≤ k :=
    (Finset.card_le_card Finset.inter_subset_left).trans hE
  have hMass : V ≤ (Finset.range (k + V) \ E).card := by
    rw [Finset.card_sdiff, Finset.card_range]
    omega
  exact Finset.exists_subset_card_eq hMass

theorem early_free_anchor_failure_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hInd : iIndepFun X P) (E : Finset ℕ) (k V : ℕ) (hE : E.card ≤ k)
    (b : ℝ) {η : ℝ} (hηOne : η ≤ 1)
    (hOne : ∀ i, i ∉ E → P.real {ω | |X i ω| < b} ≤ 1 - η) :
    P.real {ω | ¬∃ a < k + V, a ∉ E ∧ b ≤ |X a ω|} ≤ (1 - η) ^ V := by
  obtain ⟨D, hD, hCard⟩ := exists_free_prefix_subset E k V hE
  have hSub : {ω | ¬∃ a < k + V, a ∉ E ∧ b ≤ |X a ω|} ⊆
      {ω | ∀ i ∈ D, |X i ω| < b} := by
    intro ω hω i hi
    have hMem := Finset.mem_sdiff.mp (hD hi)
    by_contra h
    exact hω ⟨i, Finset.mem_range.mp hMem.1, hMem.2, le_of_not_gt h⟩
  refine (measureReal_mono hSub).trans ?_
  have hBound := independent_no_anchor_real_bound X hInd D b (sub_nonneg.mpr hηOne)
    (fun i hi => hOne i (Finset.mem_sdiff.mp (hD hi)).2)
  rwa [hCard] at hBound

end KacFiniteMomentLimitSet
