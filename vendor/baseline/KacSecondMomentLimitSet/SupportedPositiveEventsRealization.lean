import KacSecondMomentLimitSet.FiniteCoordinateEventRecurrence

set_option autoImplicit false

open MeasureTheory Filter Set KacLimitSet2611
open scoped Topology

namespace KacSecondMomentLimitSet

theorem supported_positive_events_realization {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (S : ℕ → Finset ℕ) (hS : Pairwise (fun i j => Disjoint (S i) (S j)))
    (P : ℕ → (ℕ → ℝ) → Prop) {δ : ℝ} (hδ : 0 < δ)
    (hEvents : ∀ᶠ i : ℕ in atTop, ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧
      δ ≤ (iidCoefficientMeasure ν).real E ∧
      (∀ ξ g : ℕ → ℝ, (∀ j ∈ S i, ξ j = g j) → (ξ ∈ E ↔ g ∈ E)) ∧
      ∀ ξ ∈ E, P i ξ) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∃ᶠ i : ℕ in atTop, P i ξ := by
  classical
  obtain ⟨i₀,hi₀⟩ := eventually_atTop.mp hEvents
  let E (i : ℕ) : Set (ℕ → ℝ) := if h : i₀ ≤ i then (hi₀ i h).choose else ∅
  have hE (i : ℕ) : MeasurableSet (E i) := by
    dsimp only [E]
    split_ifs with h
    · exact (hi₀ i h).choose_spec.1
    · exact MeasurableSet.empty
  have hInvariant (i : ℕ) : ∀ ξ g : ℕ → ℝ, (∀ j ∈ S i, ξ j = g j) → (ξ ∈ E i ↔ g ∈ E i) := by
    dsimp only [E]
    split_ifs with h
    · exact (hi₀ i h).choose_spec.2.2.1
    · simp only [Set.mem_empty_iff_false,iff_self,true_implies,implies_true]
  have hLower : ∀ᶠ i : ℕ in atTop, δ ≤ (iidCoefficientMeasure ν).real (E i) := by
    filter_upwards [eventually_ge_atTop i₀] with i hi
    simpa only [E,dif_pos hi] using (hi₀ i hi).choose_spec.2.1
  filter_upwards [disjoint_coordinate_supported_events_recur S hS E hE hInvariant hδ hLower] with ξ hξ
  apply hξ.mp
  filter_upwards [eventually_ge_atTop i₀] with i hi hMem
  have h := (hi₀ i hi).choose_spec.2.2.2
  exact h ξ (by simpa only [E,dif_pos hi] using hMem)

end KacSecondMomentLimitSet
