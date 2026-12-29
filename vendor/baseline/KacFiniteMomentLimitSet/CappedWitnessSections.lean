import KacFiniteMomentLimitSet.CappedFillRootSections

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset Set KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem capped_fill_joint_root_probability_le_of_witness_sections
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (τ : ℕ → ℝ)
    (hMass : ∀ i, ν (truncationSet (τ i)) ≠ 0)
    (S : Finset (Bool × ℕ)) (α : Bool → ℕ → ℝ) (n h : Bool × ℕ → ℕ) (t : Bool × ℕ → ℝ)
    (hh : ∀ s ∈ S, 0 < h s) (m : ℕ → ℝ)
    (G : Set (ℕ → ℝ)) (hG : MeasurableSet G)
    (hInvariant : ∀ᵐ z ∂cappedRowMeasure ν τ, cappedFilledRow τ z ∈ G ↔ z.1 ∈ G)
    {c : ℝ} (hc : 0 ≤ c)
    (hSection : ∀ a ∈ G,
      (Measure.infinitePi (fun i => smallCoefficientLaw ν (τ i))).real
        (⋂ s ∈ S, shallowFilledRootWitnessEvent (fun i η => η i - m i) (α s.1) a m
          (finiteOutlierIndices τ (n s) a) (n s) (h s) (t s)) ≤ c) :
    (iidCoefficientMeasure ν).real (G ∩ ⋂ s ∈ S,
      {ξ | 2 * h s ≤ shallowLogRootCount (fun i => α s.1 i * ξ i) (n s) (t s)}) ≤ c := by
  letI : ∀ i, IsProbabilityMeasure (smallCoefficientLaw ν (τ i)) := fun i => smallCoefficientLaw_probability (hMass i)
  apply capped_fill_joint_root_probability_le_of_sections τ hMass S α n h t G hG hInvariant hc
  intro a ha
  refine (measureReal_mono ?_).trans (hSection a ha)
  intro η hCount
  apply Set.mem_iInter.mpr
  intro s
  apply Set.mem_iInter.mpr
  intro hs
  exact capped_filled_root_count_event_subset_witness τ (n s) (h s) (hh s hs) (t s) a m (α s.1) (hCount s hs)

end KacFiniteMomentLimitSet
