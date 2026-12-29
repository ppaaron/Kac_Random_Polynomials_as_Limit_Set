import KacFiniteMomentLimitSet.CappedFillIdentity
import KacLimitSet2611.IndependentSectionProbability

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset Set KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem shallow_signed_joint_root_event_measurable
    (S : Finset (Bool × ℕ)) (α : Bool → ℕ → ℝ) (n h : Bool × ℕ → ℕ) (t : Bool × ℕ → ℝ) :
    MeasurableSet (⋂ s ∈ S, {ξ : ℕ → ℝ | 2 * h s ≤ shallowLogRootCount (fun i => α s.1 i * ξ i) (n s) (t s)}) := by
  apply Finset.measurableSet_biInter
  intro s _
  apply measurableSet_le measurable_const
  have hCoef : Measurable (fun ξ : ℕ → ℝ => fun i => α s.1 i * ξ i) := by fun_prop
  exact (measurable_shallowLogRootCount (n s) (t s)).comp hCoef

set_option maxHeartbeats 1800000 in
theorem capped_fill_joint_root_probability_le_of_sections
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (τ : ℕ → ℝ)
    (hMass : ∀ i, ν (truncationSet (τ i)) ≠ 0)
    (S : Finset (Bool × ℕ)) (α : Bool → ℕ → ℝ) (n h : Bool × ℕ → ℕ) (t : Bool × ℕ → ℝ)
    (G : Set (ℕ → ℝ)) (hG : MeasurableSet G)
    (hInvariant : ∀ᵐ z ∂cappedRowMeasure ν τ, cappedFilledRow τ z ∈ G ↔ z.1 ∈ G)
    {c : ℝ} (hc : 0 ≤ c)
    (hSection : ∀ a ∈ G,
      (Measure.infinitePi (fun i => smallCoefficientLaw ν (τ i))).real
        {η | ∀ s ∈ S, 2 * h s ≤ shallowLogRootCount
          (fun i => α s.1 i * cappedFilledRow τ (a, η) i) (n s) (t s)} ≤ c) :
    (iidCoefficientMeasure ν).real (G ∩ ⋂ s ∈ S,
      {ξ | 2 * h s ≤ shallowLogRootCount (fun i => α s.1 i * ξ i) (n s) (t s)}) ≤ c := by
  letI : ∀ i, IsProbabilityMeasure (smallCoefficientLaw ν (τ i)) := fun i => smallCoefficientLaw_probability (hMass i)
  letI := cappedRowMeasure_probability hMass
  let Q := Measure.infinitePi (fun i => smallCoefficientLaw ν (τ i))
  let B := ⋂ s ∈ S, {ξ : ℕ → ℝ | 2 * h s ≤ shallowLogRootCount (fun i => α s.1 i * ξ i) (n s) (t s)}
  have hBm : MeasurableSet B := shallow_signed_joint_root_event_measurable S α n h t
  let C := cappedFilledRow τ ⁻¹' B
  have hCm : MeasurableSet C := hBm.preimage (cappedFilledRow_measurable τ)
  have hSections (a : ℕ → ℝ) (ha : a ∈ G) : Q.real (Prod.mk a ⁻¹' C) ≤ c := by
    have hEq : Prod.mk a ⁻¹' C = {η | ∀ s ∈ S, 2 * h s ≤ shallowLogRootCount
        (fun i => α s.1 i * cappedFilledRow τ (a, η) i) (n s) (t s)} := by
      ext η
      simp only [C, B, Set.mem_preimage, Set.mem_iInter, Set.mem_setOf_eq]
    rw [hEq]
    exact hSection a ha
  have hBound := measureReal_prod_inter_le_of_section (iidCoefficientMeasure ν) Q G C hG hCm hc hSections
  have hEvents : cappedFilledRow τ ⁻¹' (G ∩ B) =ᵐ[cappedRowMeasure ν τ]
      ((G ×ˢ (Set.univ : Set (ℕ → ℝ))) ∩ C : Set ((ℕ → ℝ) × (ℕ → ℝ))) := by
    filter_upwards [hInvariant] with z hz
    apply propext
    change (cappedFilledRow τ z ∈ G ∧ cappedFilledRow τ z ∈ B) ↔
      ((z.1 ∈ G ∧ z.2 ∈ Set.univ) ∧ cappedFilledRow τ z ∈ B)
    simp only [Set.mem_univ, and_true]
    exact and_congr hz Iff.rfl
  rw [← (cappedFilledRow_preserving hMass).measureReal_preimage (hG.inter hBm).nullMeasurableSet,
    measureReal_congr hEvents]
  exact hBound.trans (mul_le_of_le_one_right hc measureReal_le_one)

end KacFiniteMomentLimitSet
