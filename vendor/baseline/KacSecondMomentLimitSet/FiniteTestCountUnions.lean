import KacLimitSet2611.PartitionCandidateCells

set_option autoImplicit false

open MeasureTheory Set KacLimitSet2611

namespace KacSecondMomentLimitSet

theorem measurable_real_candidate_count {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (E : Fin N → Set Ω) (hE : ∀ i, MeasurableSet (E i)) :
    Measurable (fun sample => (finiteCandidateCellCount E sample : ℝ)) :=
  (Measurable.of_discrete : Measurable (fun n : ℕ => (n : ℝ))).comp (measurable_finiteCandidateCellCount E hE)

theorem measurableSet_candidate_count_excess {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (E : Fin N → Set Ω) (hE : ∀ i, MeasurableSet (E i)) (b : ℝ) :
    MeasurableSet {sample | b ≤ (finiteCandidateCellCount E sample : ℝ)} :=
  measurableSet_le measurable_const (measurable_real_candidate_count E hE)

theorem three_test_count_excess_subset {Ω : Type*} {N : ℕ}
    (E F G : Fin N → Set Ω) (b : ℝ) :
    {sample | b ≤ (finiteCandidateCellCount (fun i => (E i ∪ F i) ∪ G i) sample : ℝ)} ⊆
      ({sample | b / 3 ≤ (finiteCandidateCellCount E sample : ℝ)} ∪
        {sample | b / 3 ≤ (finiteCandidateCellCount F sample : ℝ)}) ∪
        {sample | b / 3 ≤ (finiteCandidateCellCount G sample : ℝ)} := by
  intro sample hSample
  change b ≤ (finiteCandidateCellCount (fun i => (E i ∪ F i) ∪ G i) sample : ℝ) at hSample
  by_contra hNone
  have hE : (finiteCandidateCellCount E sample : ℝ) < b / 3 :=
    lt_of_not_ge (fun h => hNone (Or.inl (Or.inl h)))
  have hF : (finiteCandidateCellCount F sample : ℝ) < b / 3 :=
    lt_of_not_ge (fun h => hNone (Or.inl (Or.inr h)))
  have hG : (finiteCandidateCellCount G sample : ℝ) < b / 3 :=
    lt_of_not_ge (fun h => hNone (Or.inr h))
  have hFirst := finiteCandidateCellCount_union_le (fun i => E i ∪ F i) G sample
  have hSecond := finiteCandidateCellCount_union_le E F sample
  have hNatural : finiteCandidateCellCount (fun i => (E i ∪ F i) ∪ G i) sample ≤
      finiteCandidateCellCount E sample + finiteCandidateCellCount F sample + finiteCandidateCellCount G sample := by omega
  have hReal : (finiteCandidateCellCount (fun i => (E i ∪ F i) ∪ G i) sample : ℝ) ≤
      (finiteCandidateCellCount E sample : ℝ) + (finiteCandidateCellCount F sample : ℝ) +
        (finiteCandidateCellCount G sample : ℝ) := by exact_mod_cast hNatural
  linarith only [hSample, hE, hF, hG, hReal]

end KacSecondMomentLimitSet
