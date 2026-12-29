import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Real

set_option autoImplicit false

open MeasureTheory Set

namespace KacSecondMomentLimitSet

theorem compact_image_certificate_probability
    {Ω E : Type*} [TopologicalSpace Ω] [TopologicalSpace E] [T2Space Ω] [T2Space E]
    [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace Ω] [BorelSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] [P.InnerRegularCompactLTTop]
    {F : Ω → E} (hF : Continuous F) {A : Set Ω} (hA : MeasurableSet A)
    {Good : E → Prop} (hGood : ∀ ω ∈ A, Good (F ω)) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Set E, IsCompact B ∧ MeasurableSet B ∧
      P.real A-ε ≤ (P.map F).real B ∧ ∀ y ∈ B, Good y := by
  obtain ⟨K,hKA,hK,hDiff⟩ := hA.exists_isCompact_diff_lt (measure_ne_top P A)
    (ne_of_gt (ENNReal.ofReal_pos.mpr hε))
  have hKMeas : MeasurableSet K := hK.isClosed.measurableSet
  have hDiffReal : P.real (A \ K) < ε := by
    have h := (ENNReal.toReal_lt_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).mpr hDiff
    simpa only [ENNReal.toReal_ofReal hε.le] using h
  rw [measureReal_diff hKA hKMeas] at hDiffReal
  have hImage := hK.image hF
  have hImageMeas : MeasurableSet (F '' K) := hImage.isClosed.measurableSet
  refine ⟨F '' K,hImage,hImageMeas,?_,?_⟩
  · rw [map_measureReal_apply hF.measurable hImageMeas]
    have hSub : K ⊆ F ⁻¹' (F '' K) := fun x hx => ⟨x,hx,rfl⟩
    exact (by linarith : P.real A-ε ≤ P.real K).trans (measureReal_mono hSub)
  · rintro y ⟨ω,hω,rfl⟩
    exact hGood ω (hKA hω)

end KacSecondMomentLimitSet
