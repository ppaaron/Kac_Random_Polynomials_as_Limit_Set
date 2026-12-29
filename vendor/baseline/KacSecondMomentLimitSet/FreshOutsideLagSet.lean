import KacSecondMomentLimitSet.DyadicLagCoordinates

set_option autoImplicit false

open Finset

namespace KacSecondMomentLimitSet

def freshOutsideLags (n start k S B : ℕ) : Finset ℕ :=
  range (n-start+1) \ Finset.Ico (2^k) (profileBandLagStart k S B)

theorem fresh_outside_lag_sides (n start k S B : ℕ) {j : ℕ} (hj : j ∈ freshOutsideLags n start k S B) :
    j < 2^k ∨ profileBandLagStart k S B ≤ j := by
  have hNot := (mem_sdiff.mp hj).2
  simp only [mem_Ico,not_and_or,not_le,not_lt] at hNot
  exact hNot

theorem fresh_outside_lag_degree (n start k S B : ℕ) {j : ℕ} (hj : j ∈ freshOutsideLags n start k S B) :
    j ≤ n-start := by
  have h := mem_range.mp (mem_sdiff.mp hj).1
  omega

theorem fresh_lag_partition (n start k S B : ℕ) (hEnd : profileBandLagStart k S B ≤ n-start+1) :
    freshOutsideLags n start k S B ∪ Finset.Ico (2^k) (profileBandLagStart k S B) = range (n-start+1) := by
  ext j
  simp only [freshOutsideLags,mem_union,mem_sdiff,mem_range,mem_Ico]
  constructor
  · rintro (hOutside | hBand)
    · exact hOutside.1
    · exact hBand.2.trans_le hEnd
  · intro hj
    by_cases hBand : 2^k ≤ j ∧ j < profileBandLagStart k S B
    · exact Or.inr hBand
    · exact Or.inl ⟨hj,hBand⟩

end KacSecondMomentLimitSet
