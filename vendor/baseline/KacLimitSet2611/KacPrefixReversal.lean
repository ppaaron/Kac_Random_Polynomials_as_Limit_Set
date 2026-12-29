import KacLimitSet2611.KacWeakMomentLowerLimits

/-! Reversing the first n+1 coefficients preserves the iid path law.
Only the roots at -1, 0, and 1 can be lost when counting the exterior. -/
open MeasureTheory ProbabilityTheory Set

namespace KacLimitSet2611

private def reversePrefixIndex (n j : ℕ) : ℕ :=
  if j≤n then n-j else j

private theorem reversePrefixIndex_involutive (n : ℕ) :
    Function.Involutive (reversePrefixIndex n) := by
  intro j
  by_cases hj : j≤n
  · have hstep : reversePrefixIndex n j = n-j := if_pos hj
    rw [hstep,reversePrefixIndex,if_pos (Nat.sub_le n j)]
    omega
  · simp [reversePrefixIndex,hj]

def reverseCoefficientPrefix (n : ℕ) (ξ : ℕ → ℝ) : ℕ → ℝ :=
  fun j => ξ (reversePrefixIndex n j)

theorem measurePreserving_reverseCoefficientPrefix (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    MeasurePreserving (reverseCoefficientPrefix n) (iidCoefficientMeasure ν) (iidCoefficientMeasure ν) :=
  measurePreserving_iidCoefficientPaths (fun j (ξ : ℕ → ℝ) => ξ (reversePrefixIndex n j))
    (fun _ => measurable_pi_apply _)
    ((iidCoefficient_independent ν).precomp (reversePrefixIndex_involutive n).injective)
    (fun _ => (iidCoefficient_hasLaw ν _).map_eq)

private theorem kacPolynomial_reverseCoefficientPrefix (ξ : ℕ → ℝ) (n : ℕ) :
    kacPolynomial (reverseCoefficientPrefix n ξ) n =
      kacPolynomial (reverseKacCoefficients n ξ) n := by
  unfold kacPolynomial
  apply Finset.sum_congr rfl
  intro j hj
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp only [reverseCoefficientPrefix,reversePrefixIndex,if_pos hle,reverseKacCoefficients]

theorem normalizedRootCount_reversePrefix_inner_le_exterior_add (ξ : ℕ → ℝ) (n : ℕ) :
    normalizedRootCount (reverseCoefficientPrefix n ξ) (Icc (-1:ℝ) 1) n ≤
      normalizedRootCount ξ {x | 1 < |x|} n + 3/Real.log (n:ℝ) := by
  let Q := kacPolynomial (reverseKacCoefficients n ξ) n
  let B := Ioo (-1:ℝ) 1 \ {0}
  have hsub : Icc (-1:ℝ) 1 ⊆ (B∪{0}) ∪ ({-1}∪{1}) := by
    intro x hx
    by_cases h₁ : x = -1
    · exact Or.inr (Or.inl (show x∈({-1}:Set ℝ) from h₁))
    by_cases h₂ : x = 1
    · exact Or.inr (Or.inr (show x∈({1}:Set ℝ) from h₂))
    by_cases h₀ : x = 0
    · exact Or.inl (Or.inr (show x∈({0}:Set ℝ) from h₀))
    exact Or.inl (Or.inl ⟨⟨lt_of_le_of_ne hx.1 (Ne.symm h₁),lt_of_le_of_ne hx.2 h₂⟩,h₀⟩)
  have hL := (realRootCount_mono Q hsub).trans (realRootCount_union_le Q _ _)
  have hA := realRootCount_union_le Q B {0}
  have hB := realRootCount_union_le Q {-1} {1}
  have hU : realRootCount Q (Icc (-1:ℝ) 1) ≤ realRootCount (kacPolynomial ξ n) {x | 1 < |x|} + 3 := by
    have h := realRootCount_reverse_unit_eq_exterior ξ n
    change realRootCount Q B = _ at h
    have h0 := realRootCount_singleton_le_one Q 0
    have h1 := realRootCount_singleton_le_one Q (-1)
    have h2 := realRootCount_singleton_le_one Q 1
    omega
  simp only [normalizedRootCount,kacPolynomial_reverseCoefficientPrefix]
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Real.log_natCast_nonneg n)
  exact_mod_cast hU

end KacLimitSet2611

