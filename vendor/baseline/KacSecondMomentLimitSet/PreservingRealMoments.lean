import Mathlib.Probability.Moments.Covariance

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace KacSecondMomentLimitSet

theorem integral_comp_preserving_measurable
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {F : Ω' → Ω}
    (hF : MeasurePreserving F Q P) (f : Ω → ℝ) (hf : Measurable f) :
    (∫ ω, f (F ω) ∂ Q) = ∫ ω, f ω ∂ P := by
  rw [←hF.map_eq,integral_map hF.measurable.aemeasurable hf.aestronglyMeasurable]

theorem covariance_comp_preserving_measurable
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {F : Ω' → Ω}
    (hF : MeasurePreserving F Q P) (f g : Ω → ℝ) (hf : Measurable f) (hg : Measurable g) :
    covariance (fun ω => f (F ω)) (fun ω => g (F ω)) Q = covariance f g P := by
  rw [←hF.map_eq,covariance_map_fun hf.aestronglyMeasurable hg.aestronglyMeasurable hF.measurable.aemeasurable]

end KacSecondMomentLimitSet
