import KacSecondMomentLimitSet.FiniteCoordinateEventRepresentation
import KacSecondMomentLimitSet.DisjointCoordinateFamilies
import KacLimitSet2611.IndependentBlockLimsup
import KacLimitSet2611.HarmonicDivergence

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset Filter KacLimitSet2611
open scoped BigOperators Topology

namespace KacSecondMomentLimitSet

theorem disjoint_coordinate_supported_events_independent {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {ι : Type*} (S : ι → Finset ℕ) (hS : Pairwise (fun i j => Disjoint (S i) (S j)))
    (E : ι → Set (ℕ → ℝ)) (hE : ∀ i, MeasurableSet (E i))
    (hInvariant : ∀ i, ∀ ξ g : ℕ → ℝ, (∀ j ∈ S i, ξ j = g j) → (ξ ∈ E i ↔ g ∈ E i)) :
    iIndepSet E (iidCoefficientMeasure ν) := by
  choose A hA hPreimage using fun i => finite_coordinate_event_representation (S i) (hE i) (hInvariant i)
  apply (iIndepSet_iff_meas_biInter hE).mpr
  intro I
  have hInd := disjoint_finite_coordinate_families_independent (ν := ν) S hS
  have h := hInd.measure_inter_preimage_eq_mul I (fun i _ => hA i)
  simpa only [hPreimage] using h

theorem disjoint_coordinate_supported_events_recur {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (S : ℕ → Finset ℕ) (hS : Pairwise (fun i j => Disjoint (S i) (S j)))
    (E : ℕ → Set (ℕ → ℝ)) (hE : ∀ i, MeasurableSet (E i))
    (hInvariant : ∀ i, ∀ ξ g : ℕ → ℝ, (∀ j ∈ S i, ξ j = g j) → (ξ ∈ E i ↔ g ∈ E i))
    {δ : ℝ} (hδ : 0 < δ) (hLower : ∀ᶠ i : ℕ in atTop, δ ≤ (iidCoefficientMeasure ν).real (E i)) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∃ᶠ i : ℕ in atTop, ξ ∈ E i := by
  have hInd := disjoint_coordinate_supported_events_independent (ν := ν) S hS E hE hInvariant
  have hDiverge : (∑' i : ℕ, (iidCoefficientMeasure ν) (E i)) = ⊤ := by
    apply tsum_eq_top_of_eventual_harmonic_lower_bound hδ
    filter_upwards [hLower] with i hi
    have hSmall : δ/((i : ℝ)+1) ≤ δ := div_le_self hδ.le (by nlinarith [Nat.cast_nonneg (α := ℝ) i])
    exact (ENNReal.ofReal_le_ofReal (hSmall.trans hi)).trans ENNReal.ofReal_toReal_le
  exact ae_frequently_mem_of_independent_divergence hE hInd hDiverge

end KacSecondMomentLimitSet
