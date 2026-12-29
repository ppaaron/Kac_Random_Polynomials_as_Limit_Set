import KacFiniteMomentLimitSet.CappedFillRootSections

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem capped_event_probability_le_of_sections
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (τ : ℕ → ℝ)
    (hMass : ∀ i, ν (truncationSet (τ i)) ≠ 0)
    (G B : Set (ℕ → ℝ)) (hG : MeasurableSet G) (hB : MeasurableSet B)
    (hInvariant : ∀ᵐ z ∂cappedRowMeasure ν τ, cappedFilledRow τ z ∈ G ↔ z.1 ∈ G)
    {c : ℝ} (hc : 0 ≤ c)
    (hSection : ∀ a ∈ G,
      (Measure.infinitePi (fun i => smallCoefficientLaw ν (τ i))).real
        {η | cappedFilledRow τ (a, η) ∈ B} ≤ c) :
    (iidCoefficientMeasure ν).real (G ∩ B) ≤ c := by
  letI : ∀ i, IsProbabilityMeasure (smallCoefficientLaw ν (τ i)) := fun i => smallCoefficientLaw_probability (hMass i)
  letI := cappedRowMeasure_probability hMass
  let Q := Measure.infinitePi (fun i => smallCoefficientLaw ν (τ i))
  let C := cappedFilledRow τ ⁻¹' B
  have hC : MeasurableSet C := hB.preimage (cappedFilledRow_measurable τ)
  have hSections (a : ℕ → ℝ) (ha : a ∈ G) : Q.real (Prod.mk a ⁻¹' C) ≤ c := hSection a ha
  have hBound := measureReal_prod_inter_le_of_section (iidCoefficientMeasure ν) Q G C hG hC hc hSections
  have hEvents : cappedFilledRow τ ⁻¹' (G ∩ B) =ᵐ[cappedRowMeasure ν τ]
      ((G ×ˢ (Set.univ : Set (ℕ → ℝ))) ∩ C : Set ((ℕ → ℝ) × (ℕ → ℝ))) := by
    filter_upwards [hInvariant] with z hz
    apply propext
    change (cappedFilledRow τ z ∈ G ∧ cappedFilledRow τ z ∈ B) ↔
      ((z.1 ∈ G ∧ z.2 ∈ Set.univ) ∧ cappedFilledRow τ z ∈ B)
    simp only [Set.mem_univ, and_true]
    exact and_congr hz Iff.rfl
  rw [← (cappedFilledRow_preserving hMass).measureReal_preimage (hG.inter hB).nullMeasurableSet,
    measureReal_congr hEvents]
  exact hBound.trans (mul_le_of_le_one_right hc measureReal_le_one)

end KacFiniteMomentLimitSet
