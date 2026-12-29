import KacSecondMomentLimitSet.FiniteCoordinateEvents
import KacSecondMomentLimitSet.CompactImageCertificate
import Mathlib

set_option autoImplicit false

open MeasureTheory Set KacLimitSet2611

namespace KacSecondMomentLimitSet

theorem finite_coordinate_compact_good_certificate {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (J : Finset ℕ) {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) {Good : (ℕ → ℝ) → Prop}
    (hGood : ∀ ξ ∈ A, Good ξ)
    (hInvariant : ∀ ξ g, finiteSetVector J ξ = finiteSetVector J g → Good ξ → Good g)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : Set (J → ℝ), IsCompact B ∧ MeasurableSet B ∧
      (iidCoefficientMeasure ν).real A-δ ≤ (finiteSetVectorMeasure ν J).real B ∧
      ∀ ξ : ℕ → ℝ, finiteSetVector J ξ ∈ B → Good ξ := by
  let VGood (v : J → ℝ) : Prop := ∀ ξ : ℕ → ℝ, finiteSetVector J ξ = v → Good ξ
  have hVGood : ∀ ξ ∈ A, VGood (finiteSetVector J ξ) := by
    intro ξ hξ g hg
    exact hInvariant ξ g hg.symm (hGood ξ hξ)
  obtain ⟨B,hCompact,hB,hProb,hCert⟩ := compact_image_certificate_probability (P := iidCoefficientMeasure ν)
    (continuous_finiteSetVector J) hA hVGood hδ
  exact ⟨B,hCompact,hB,hProb,fun ξ hξ => hCert (finiteSetVector J ξ) hξ ξ rfl⟩

end KacSecondMomentLimitSet
