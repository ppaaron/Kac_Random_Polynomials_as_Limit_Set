import KacSecondMomentLimitSet.SecondMomentFullConclusion
import KacSecondMomentLimitSet.VarianceRescaling

set_option autoImplicit false

open MeasureTheory Filter Set KacLimitSet2611
open scoped Topology

namespace KacSecondMomentLimitSet

theorem paper_theorem_1_1 {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hMean : Centered ν) (hMoment : FiniteSecondMoment ν) (hVariance : PositiveSecondMoment ν) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, FullConclusion ξ := by
  exact iid_result_of_standardized_result hMean hVariance
    (fun ν₁ _ hStd => second_moment_full_conclusion_standardized hStd)

theorem paper_theorem_1_1_verified : PaperTheorem11 := by
  intro ν hProb hMean hMoment hVariance
  letI : IsProbabilityMeasure ν := hProb
  exact paper_theorem_1_1 hMean hMoment hVariance

theorem finite_second_moment_limit_sets {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hMean : (∫ x : ℝ, x ∂ν) = 0)
    (hMoment : Integrable (fun x : ℝ => x^2) ν)
    (hVariance : 0 < ∫ x : ℝ, x^2 ∂ν) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      Tendsto (normalizedRootCount ξ (Icc (-1) 1)) atTop (𝓝 (1/Real.pi)) ∧
      HasKacLimitInterval (normalizedRootCount ξ {x | 1 < |x|}) 0 d ∧
      HasKacLimitInterval (normalizedRootCount ξ univ) (1/Real.pi) (1/Real.pi+d) :=
  paper_theorem_1_1 hMean hMoment hVariance

end KacSecondMomentLimitSet
