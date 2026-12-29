import KacLimitSet2611.KacPrefixApproximation
import KacFiniteMomentLimitSet.CommonPathCouplings

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

def signedPrefixFailure (β : Bool → ℝ) (u : ℝ) (n : ℕ) : Set ((ℕ → ℝ) × (ℕ → ℝ)) :=
  {z | ∃ j ≤ n, ∃ σ : Bool, u * Real.sqrt (n : ℝ) ≤ |kacSignedPrefixDifference z.1 z.2 (β σ) j|}

theorem measurableSet_signedPrefixFailure (β : Bool → ℝ) (u : ℝ) (n : ℕ) :
    MeasurableSet (signedPrefixFailure β u n) := by
  have hPref (j : ℕ) (σ : Bool) : Measurable (fun z : (ℕ → ℝ) × (ℕ → ℝ) =>
      kacSignedPrefixDifference z.1 z.2 (β σ) j) := by
    exact Finset.measurable_sum _ (fun i _ =>
      (((measurable_pi_apply i).comp measurable_fst).sub ((measurable_pi_apply i).comp measurable_snd)).const_mul _)
  have heq : signedPrefixFailure β u n = ⋃ j : Fin (n + 1), ⋃ σ : Bool,
      {z : (ℕ → ℝ) × (ℕ → ℝ) | u * Real.sqrt (n : ℝ) ≤ |kacSignedPrefixDifference z.1 z.2 (β σ) j.val|} := by
    ext z
    constructor
    · rintro ⟨j, hj, σ, h⟩
      exact Set.mem_iUnion.mpr ⟨⟨j, by omega⟩, Set.mem_iUnion.mpr ⟨σ, h⟩⟩
    · intro h
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
      obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp hj
      exact ⟨j.val, by omega, σ, hσ⟩
  rw [heq]
  exact MeasurableSet.iUnion (fun j => MeasurableSet.iUnion (fun σ =>
    measurableSet_le measurable_const (hPref j.val σ).abs))

theorem signed_prefix_failure_triangle
    (β : Bool → ℝ) (u : ℝ) (n : ℕ) (ξ η g : ℕ → ℝ)
    (h : (ξ, g) ∈ signedPrefixFailure β u n) :
    (ξ, η) ∈ signedPrefixFailure β (u / 2) n ∨ (η, g) ∈ signedPrefixFailure β (u / 2) n := by
  obtain ⟨j, hj, σ, hLarge⟩ := h
  by_cases hFirst : (u / 2) * Real.sqrt (n : ℝ) ≤ |kacSignedPrefixDifference ξ η (β σ) j|
  · exact Or.inl ⟨j, hj, σ, hFirst⟩
  · apply Or.inr
    refine ⟨j, hj, σ, ?_⟩
    have hSplit : kacSignedPrefixDifference ξ g (β σ) j =
        kacSignedPrefixDifference ξ η (β σ) j + kacSignedPrefixDifference η g (β σ) j := by
      simp only [kacSignedPrefixDifference, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    rw [hSplit] at hLarge
    have hh := abs_add_le (kacSignedPrefixDifference ξ η (β σ) j) (kacSignedPrefixDifference η g (β σ) j)
    linarith only [hLarge, hh, lt_of_not_ge hFirst]

theorem measureReal_mono_of_ae_subset
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {S T : Set Ω} (h : S ≤ᵐ[P] T) : P.real S ≤ P.real T :=
  ENNReal.toReal_mono (measure_ne_top P T) (measure_mono_ae h)

end KacSecondMomentLimitSet
