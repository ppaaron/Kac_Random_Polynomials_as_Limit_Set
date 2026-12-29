import KacSecondMomentLimitSet.IidCoordinateReindexing
import KacSecondMomentLimitSet.FiniteCoordinateEvents

set_option autoImplicit false

open MeasureTheory KacLimitSet2611

namespace KacSecondMomentLimitSet

def freshReverseIndex (n start j : ℕ) : ℕ :=
  if j < n-start+1 then n-j else n+1+(j-(n-start+1))

def freshReversedPath (n start : ℕ) (ξ : ℕ → ℝ) (j : ℕ) : ℝ := ξ (freshReverseIndex n start j)

theorem fresh_reverse_index_injective {n start : ℕ} (hStart : start ≤ n) :
    Function.Injective (freshReverseIndex n start) := by
  intro i j h
  simp only [freshReverseIndex] at h
  split_ifs at h <;> omega

theorem fresh_reversed_path_preserving {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {n start : ℕ} (hStart : start ≤ n) :
    MeasurePreserving (freshReversedPath n start) (iidCoefficientMeasure ν) (iidCoefficientMeasure ν) :=
  iid_injective_path_reindex_preserving (freshReverseIndex n start) (fresh_reverse_index_injective hStart)

theorem fresh_reversed_path_initial (n start : ℕ) (ξ : ℕ → ℝ) {j : ℕ} (hj : j ≤ n-start) :
    freshReversedPath n start ξ j = ξ (n-j) := by
  simp only [freshReversedPath,freshReverseIndex,if_pos (by omega : j < n-start+1)]

theorem fresh_reverse_index_mem_block {n start j : ℕ} (hStart : start ≤ n) (hj : j ≤ n-start) :
    start ≤ freshReverseIndex n start j ∧ freshReverseIndex n start j ≤ n := by
  simp only [freshReverseIndex,if_pos (by omega : j < n-start+1)]
  omega

theorem fresh_reversed_path_finite_coordinates {n start : ℕ} (hStart : start ≤ n)
    {ξ g : ℕ → ℝ} (hSame : ∀ i, start ≤ i → i ≤ n → ξ i = g i) :
    ∀ j ≤ n-start, freshReversedPath n start ξ j = freshReversedPath n start g j := by
  intro j hj
  exact hSame _ (fresh_reverse_index_mem_block hStart hj).1 (fresh_reverse_index_mem_block hStart hj).2

end KacSecondMomentLimitSet
