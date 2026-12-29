import KacSecondMomentLimitSet.GaussianRationalPathInjection

set_option autoImplicit false

open MeasureTheory Filter Set KacLimitSet2611

namespace KacSecondMomentLimitSet

noncomputable def gaussianRationalPathMeasure : Measure (ℚ → ℝ) :=
  gaussianCoefficientMeasure.map gaussianRationalPath

instance : IsProbabilityMeasure gaussianRationalPathMeasure :=
  Measure.isProbabilityMeasure_map measurable_gaussianRationalPath.aemeasurable

theorem gaussian_rational_path_event_representation {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) :
    ∃ B : Set (ℚ → ℝ), MeasurableSet B ∧ gaussianRationalPathMeasure.real B = gaussianCoefficientMeasure.real A ∧
      (gaussianRationalPath ⁻¹' B =ᵐ[gaussianCoefficientMeasure] A) ∧
      ∀ f ∈ B, ∃ g ∈ A, gaussianRationalPath g = f := by
  obtain ⟨S,hS,hNull,hInj⟩ := exists_full_gaussian_rational_path_injection
  let B := gaussianRationalPath '' (A ∩ S)
  have hB : MeasurableSet B := (hA.inter hS).image_of_measurable_injOn measurable_gaussianRationalPath
    (hInj.mono Set.inter_subset_right)
  have hFull : ∀ᵐ g ∂gaussianCoefficientMeasure, g ∈ S := by
    rw [ae_iff]
    exact hNull
  have hEq : gaussianRationalPath ⁻¹' B =ᵐ[gaussianCoefficientMeasure] A := by
    filter_upwards [hFull] with g hg
    apply propext
    constructor
    · rintro ⟨h,⟨hhA,hhS⟩,hhEq⟩
      have hEq := hInj hhS hg hhEq
      simpa only [hEq] using hhA
    · intro hgA
      exact ⟨g,⟨hgA,hg⟩,rfl⟩
  refine ⟨B,hB,?_,hEq,?_⟩
  · change (gaussianCoefficientMeasure.map gaussianRationalPath).real B = _
    rw [map_measureReal_apply measurable_gaussianRationalPath hB]
    exact measureReal_congr hEq
  · rintro f ⟨g,hg,he⟩
    exact ⟨g,hg.1,he⟩

end KacSecondMomentLimitSet
