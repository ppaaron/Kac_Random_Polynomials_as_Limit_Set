import KacFiniteMomentLimitSet.CappedMeanBudget

set_option autoImplicit false

open MeasureTheory Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem capped_mean_square_budget_on_subset (ν : Measure ℝ) (L : ℝ) (N : ℕ)
    (hBudget : (∑ i ∈ Finset.range N, truncationMean ν (outlierThreshold L i) ^ 2) ≤ 4 / L ^ 2)
    (D : Finset ℕ) (hD : D ⊆ Finset.range N) :
    (∑ i ∈ D, truncationMean ν (outlierThreshold L i) ^ 2) ≤ (2 / L) ^ 2 := by
  have h := (Finset.sum_le_sum_of_subset_of_nonneg hD (fun _ _ _ => sq_nonneg _)).trans hBudget
  simpa only [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using h

end KacFiniteMomentLimitSet
