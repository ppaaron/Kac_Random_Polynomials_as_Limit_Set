import KacSecondMomentLimitSet.CompactImageCertificate
import Mathlib.Dynamics.Ergodic.MeasurePreserving

set_option autoImplicit false

open MeasureTheory Set

namespace KacSecondMomentLimitSet

theorem compact_marginal_certificate_from_good_event
    {Ω E Γ : Type*} [TopologicalSpace Ω] [TopologicalSpace E] [T2Space Ω] [T2Space E]
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace Γ] [BorelSpace Ω] [BorelSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] [P.InnerRegularCompactLTTop] {μ : Measure Γ}
    {X : Ω → E} (hX : Continuous X) {Y : Ω → Γ} (hY : MeasurePreserving Y P μ)
    {A : Set Γ} (hA : MeasurableSet A) {Bad : Set Ω} (hBad : MeasurableSet Bad)
    {Good : E → Prop} (hGood : ∀ ω, Y ω ∈ A → ω ∉ Bad → Good (X ω))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : Set E, IsCompact B ∧ MeasurableSet B ∧
      μ.real A-P.real Bad-δ ≤ (P.map X).real B ∧ ∀ y ∈ B, Good y := by
  have hYM := hY.measurable
  have hProb : μ.real A-P.real Bad ≤ P.real (Y ⁻¹' A \ Bad) := by
    have hDiff := le_measureReal_diff (μ := P) (s₁ := Y ⁻¹' A) (s₂ := Bad)
    have hMarginal : P.real (Y ⁻¹' A) = μ.real A := by
      exact congrArg ENNReal.toReal (hY.measure_preimage hA.nullMeasurableSet)
    linarith only [hDiff,hMarginal]
  obtain ⟨B,hCompact,hMeas,hLower,hCert⟩ := compact_image_certificate_probability (P := P) (Good := Good) hX
    ((hYM hA).diff hBad) (fun ω hω => hGood ω hω.1 hω.2) hδ
  exact ⟨B,hCompact,hMeas,(sub_le_sub_right hProb δ).trans hLower,hCert⟩

end KacSecondMomentLimitSet
