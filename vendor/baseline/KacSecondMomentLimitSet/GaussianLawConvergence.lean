import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped Topology InnerProductSpace

namespace KacSecondMomentLimitSet

noncomputable def gaussianLawProbability {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E} (hX : HasGaussianLaw X P) : ProbabilityMeasure E :=
  ⟨P.map X, Measure.isProbabilityMeasure_map hX.aemeasurable⟩

theorem gaussian_laws_tendsto_of_linear_moments
    {Ω Ω₀ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} {P₀ : Measure Ω₀} [IsProbabilityMeasure P] [IsProbabilityMeasure P₀]
    (X : ℕ → Ω → E) (X₀ : Ω₀ → E) (hX : ∀ n, HasGaussianLaw (X n) P) (hX₀ : HasGaussianLaw X₀ P₀)
    (hMean : ∀ t : E, Tendsto (fun n => ∫ ω, ⟪t,X n ω⟫_ℝ ∂ P) atTop (𝓝 (∫ ω, ⟪t,X₀ ω⟫_ℝ ∂ P₀)))
    (hVar : ∀ t : E, Tendsto (fun n => variance (fun ω => ⟪t,X n ω⟫_ℝ) P) atTop
      (𝓝 (variance (fun ω => ⟪t,X₀ ω⟫_ℝ) P₀))) :
    Tendsto (fun n => gaussianLawProbability (hX n)) atTop (𝓝 (gaussianLawProbability hX₀)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  change Tendsto (fun n => charFun (P.map (X n)) t) atTop (𝓝 (charFun (P₀.map X₀) t))
  have hMeanC := Complex.continuous_ofReal.continuousAt.tendsto.comp (hMean t)
  have hVarC := Complex.continuous_ofReal.continuousAt.tendsto.comp (hVar t)
  have hExp := Complex.continuous_exp.continuousAt.tendsto.comp ((hMeanC.mul_const Complex.I).sub (hVarC.div_const 2))
  have hEq (n : ℕ) := (hX n).charFun_map_eq t
  simpa only [hEq,hX₀.charFun_map_eq t] using hExp

end KacSecondMomentLimitSet
