import KacFiniteMomentLimitSet.CappedFillIdentity
import KacFiniteMomentLimitSet.AdmissibleRevealedRemainder

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset

namespace KacFiniteMomentLimitSet

theorem capped_fill_logarithmic_outlier_data_preserved
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (L : ℝ)
    (hMass : ∀ i, ν (truncationSet (outlierThreshold L i)) ≠ 0) :
    ∀ᵐ z ∂cappedRowMeasure ν (outlierThreshold L),
      (fun i => logarithmicOutlierCost L i (cappedFilledRow (outlierThreshold L) z i)) =
        (fun i => logarithmicOutlierCost L i (z.1 i)) ∧
      ∀ n, finiteOutlierIndices (outlierThreshold L) n (cappedFilledRow (outlierThreshold L) z) =
        finiteOutlierIndices (outlierThreshold L) n z.1 := by
  filter_upwards [capped_row_flags_and_cost_preserved hMass] with z hz
  constructor
  · funext i
    exact (hz i).2.2 (1 + Real.log ((i : ℝ) + 1))
  · intro n
    ext i
    simp only [finiteOutlierIndices, Finset.mem_filter]
    exact and_congr Iff.rfl (hz i).1

theorem capped_fill_outlier_predicate_invariant
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (L : ℝ)
    (hMass : ∀ i, ν (truncationSet (outlierThreshold L i)) ≠ 0)
    (n : ℕ) (Q : Finset ℕ → (ℕ → ℝ) → Prop) :
    ∀ᵐ z ∂cappedRowMeasure ν (outlierThreshold L),
      Q (finiteOutlierIndices (outlierThreshold L) n (cappedFilledRow (outlierThreshold L) z))
        (fun i => logarithmicOutlierCost L i (cappedFilledRow (outlierThreshold L) z i)) ↔
      Q (finiteOutlierIndices (outlierThreshold L) n z.1) (fun i => logarithmicOutlierCost L i (z.1 i)) := by
  filter_upwards [capped_fill_logarithmic_outlier_data_preserved L hMass] with z hz
  rw [hz.1, hz.2 n]

end KacFiniteMomentLimitSet
