import KacSecondMomentLimitSet.PaperStatements

set_option autoImplicit false

open MeasureTheory

namespace KacSecondMomentLimitSet

/-- The previously verified result, with its stronger moment premise retained. -/
theorem finite_power_moment_full_conclusion
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hStd : Standardized ν)
    (hM : KacFiniteMomentLimitSet.HasFinitePowerMoment ν) :
    ∀ᵐ ξ ∂KacLimitSet2611.iidCoefficientMeasure ν, FullConclusion ξ := by
  filter_upwards [KacFiniteMomentLimitSet.finiteMoment_inner_strong_law hStd hM,
    KacFiniteMomentLimitSet.paper_theorem_1_3 hStd hM] with ξ hInner hFull
  exact ⟨hInner, hFull.2, hFull.1⟩

end KacSecondMomentLimitSet
