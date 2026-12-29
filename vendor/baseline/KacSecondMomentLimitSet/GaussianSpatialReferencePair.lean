import KacSecondMomentLimitSet.GaussianSpatialPathMixing

set_option autoImplicit false

open MeasureTheory Filter Set KacLimitSet2611
open scoped Topology

namespace KacSecondMomentLimitSet

theorem gaussian_spatial_reference_pair_probability
    (b : ℕ → ℝ) (hb : Tendsto b atTop atTop) {A B : Set (ℕ → ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∃ E : ℕ → Set (ℕ → ℝ), (∀ n, MeasurableSet (E n)) ∧
      Tendsto (fun n => gaussianCoefficientMeasure.real (E n)) atTop
        (𝓝 (gaussianCoefficientMeasure.real A*gaussianCoefficientMeasure.real B)) ∧
      ∀ n g, g ∈ E n → ∃ g₁ ∈ A, ∃ g₂ ∈ B,
        (∀ u : ℝ, gaussianRegularProcess (u+b n) g = gaussianRegularProcess u g₁) ∧
        (∀ u : ℝ, gaussianRegularProcess (-b n-u) g = gaussianRegularProcess u g₂) := by
  obtain ⟨C,hC,hPC,hEqC,hLiftC⟩ := gaussian_rational_path_event_representation hA
  obtain ⟨D,hD,hPD,hEqD,hLiftD⟩ := gaussian_rational_path_event_representation hB
  let X (n : ℕ) (g : ℕ → ℝ) (q : ℚ) := gaussianRegularProcess ((q : ℝ)+b n) g
  let Y (n : ℕ) (g : ℕ → ℝ) (q : ℚ) := gaussianRegularProcess (-b n-(q : ℝ)) g
  let E (n : ℕ) : Set (ℕ → ℝ) := (X n ⁻¹' C) ∩ (Y n ⁻¹' D)
  refine ⟨E,?_,?_,?_⟩
  · intro n
    exact (hC.preimage (gaussian_translated_rational_path_preserving (b n)).measurable).inter
      (hD.preimage (gaussian_reflected_rational_path_preserving (-b n)).measurable)
  · have h := gaussian_spatial_path_event_probability_tendsto b hb hC hD
    rw [hPC,hPD] at h
    exact h
  · intro n g hg
    obtain ⟨g₁,hg₁,hPath₁⟩ := hLiftC (X n g) hg.1
    obtain ⟨g₂,hg₂,hPath₂⟩ := hLiftD (Y n g) hg.2
    have hFull₁ : (fun u => gaussianRegularProcess (u+b n) g) = (fun u => gaussianRegularProcess u g₁) :=
      Rat.denseRange_cast.equalizer
        ((gaussianRegularProcess_continuous g).comp (continuous_id.add_const (b n)))
        (gaussianRegularProcess_continuous g₁) hPath₁.symm
    have hFull₂ : (fun u => gaussianRegularProcess (-b n-u) g) = (fun u => gaussianRegularProcess u g₂) :=
      Rat.denseRange_cast.equalizer
        ((gaussianRegularProcess_continuous g).comp (continuous_const.sub continuous_id))
        (gaussianRegularProcess_continuous g₂) hPath₂.symm
    exact ⟨g₁,hg₁,g₂,hg₂,fun u => congrFun hFull₁ u,fun u => congrFun hFull₂ u⟩

end KacSecondMomentLimitSet
