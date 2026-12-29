import KacLimitSet2611.GaussianStationaryCounts
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset KacLimitSet2611

namespace KacSecondMomentLimitSet

theorem gaussian_law_comp_preserving
    {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} {Q : Measure Ω'} {X : Ω → E} {F : Ω' → Ω}
    (hX : HasGaussianLaw X P) (hXm : Measurable X) (hF : MeasurePreserving F Q P) :
    HasGaussianLaw (X ∘ F) Q := by
  constructor
  rw [←Measure.map_map hXm hF.measurable,hF.map_eq]
  exact hX.isGaussian_map

theorem gaussian_finite_samples_hasGaussianLaw {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    HasGaussianLaw (fun g i => gaussianRegularProcess (u i) g) gaussianCoefficientMeasure := by
  classical
  let X (i : ι) (g : ℕ → ℝ) := gaussianRegularProcess (u i) g
  have hProc : IsGaussianProcess X gaussianCoefficientMeasure := gaussianRegularProcess_isGaussian.comp_right u
  let L : (↥(univ : Finset ι) → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (⟨i,mem_univ i⟩ : ↥(univ : Finset ι)))
  exact (hProc.hasGaussianLaw univ).map_fun L

theorem measurable_gaussian_finite_samples {ι : Type*} (u : ι → ℝ) :
    Measurable (fun g i => gaussianRegularProcess (u i) g) :=
  measurable_pi_lambda _ (fun i => measurable_gaussianRegularProcess (u i))

end KacSecondMomentLimitSet
