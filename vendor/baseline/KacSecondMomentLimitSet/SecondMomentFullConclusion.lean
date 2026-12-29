import KacSecondMomentLimitSet.SecondMomentExteriorLimitSet
import KacSecondMomentLimitSet.SecondMomentInnerStrongLaw
import KacFiniteMomentLimitSet.IntervalTranslation

set_option autoImplicit false

open MeasureTheory KacLimitSet2611

namespace KacSecondMomentLimitSet

theorem second_moment_full_conclusion_standardized {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hStd : Standardized ν) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, FullConclusion ξ := by
  have hM := standardized_finite_second_moment hStd
  filter_upwards [second_moment_inner_strong_law hM hStd.1 hStd.2,
    second_moment_exterior_limit_set hM hStd.1 hStd.2] with ξ hInner hExterior
  exact ⟨hInner,hExterior,KacFiniteMomentLimitSet.wholeLine_of_exterior_and_inner hExterior hInner⟩

end KacSecondMomentLimitSet
