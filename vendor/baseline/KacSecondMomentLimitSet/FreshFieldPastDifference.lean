import KacSecondMomentLimitSet.FiniteIidKacField
import KacSecondMomentLimitSet.FreshReversedPath
import KacFiniteMomentLimitSet.KacSparseRowBridge

set_option autoImplicit false

open Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem finite_iid_range_field_eq_section (ξ : ℕ → ℝ) (σ : ℝ) (n : ℕ) (z : ℂ) :
    finiteIidKacField (range (n+1)) σ ξ z = complexNormalizedSection (signedKacCoefficients σ ξ) n z := by
  simp only [finiteIidKacField,complexNormalizedSection,mul_sum,signedKacCoefficients]
  apply sum_congr rfl
  intro j hj
  ring

theorem finite_iid_field_Ico (ξ : ℕ → ℝ) (σ : ℝ) {m M : ℕ} (hmM : m ≤ M) (z : ℂ) :
    finiteIidKacField (Finset.Ico m M) σ ξ z =
      finiteIidKacField (range M) σ ξ z-finiteIidKacField (range m) σ ξ z :=
  sum_Ico_eq_sub _ hmM

theorem fresh_field_past_difference (ξ : ℕ → ℝ) (σ : ℝ) (n start : ℕ) (z : ℂ) :
    complexNormalizedSection (signedKacCoefficients σ (reverseKacCoefficients n ξ)) n z-
      finiteIidKacField (range (n-start+1)) σ (freshReversedPath n start ξ) z =
        finiteIidKacField (Finset.Ico (n-start+1) (n+1)) σ (reverseKacCoefficients n ξ) z := by
  rw [finite_iid_field_Ico _ _ (by omega),←finite_iid_range_field_eq_section]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [fresh_reversed_path_initial n start ξ (by have h := mem_range.mp hj; omega)]
  rfl

end KacSecondMomentLimitSet
