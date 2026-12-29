import KacSecondMomentLimitSet.ClippedStandardization
import KacLimitSet2611.CouplingViaConditionalLaw

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set KacLimitSet2611

namespace KacSecondMomentLimitSet

theorem lift_clipped_coefficient_path
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (B : ℝ)
    (X : Ω → ℕ → ℝ) (hX : MeasurePreserving X P (iidCoefficientMeasure (clippedStandardLaw ν B))) :
    ∃ R : Measure (Ω × (ℕ → ℝ)), IsProbabilityMeasure R ∧
      R.map Prod.fst = P ∧ R.map Prod.snd = iidCoefficientMeasure ν ∧
      ∀ᵐ z ∂ R, ∀ i : ℕ, X z.1 i = clippedStandardize ν B (z.2 i) := by
  letI := clippedStandardLaw_probability (ν := ν) B
  let T (ξ : ℕ → ℝ) := fun i => clippedStandardize ν B (ξ i)
  have hT : Measurable T := measurable_pi_lambda _
    (fun i => (measurable_clippedStandardize ν B).comp (measurable_pi_apply i))
  have hLaw : (iidCoefficientMeasure ν).map T = iidCoefficientMeasure (clippedStandardLaw ν B) := by
    exact Measure.infinitePi_map_pi _ (fun _ => measurable_clippedStandardize ν B)
  obtain ⟨R, hR, hFirst, hSecond, hEq⟩ :=
    exists_sample_with_statistic P (iidCoefficientMeasure ν) hX.measurable hT (hX.map_eq.trans hLaw.symm)
  refine ⟨R, hR, hFirst, hSecond, ?_⟩
  filter_upwards [hEq] with z hz
  exact fun i => congrFun hz i

end KacSecondMomentLimitSet
