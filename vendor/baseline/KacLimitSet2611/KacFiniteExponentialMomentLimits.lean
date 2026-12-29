import KacLimitSet2611.KacFiniteAbsoluteMomentLiminf
import KacLimitSet2611.KacFiniteExponentialMomentLimsup

/-! The two endpoints on one probability-one event, under the absolute
exponential moment assumption of the main theorem. -/
open Filter MeasureTheory Set

namespace KacLimitSet2611

/-- Theorem 1.2(1) for distinct real roots, together with both exterior endpoints. -/
theorem iidKac_endpoint_limits_of_finite_absolute_exponential_moment
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hExp : HasAbsoluteExponentialMoment ν)
    (hme : (∫ x : ℝ, x ∂ν)=0) (hsq : (∫ x : ℝ, x^2 ∂ν)=1) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      (liminf (normalizedRootCount ξ univ) atTop = 1/Real.pi ∧
        limsup (normalizedRootCount ξ univ) atTop = 1/Real.pi+kacCriticalLevel) ∧
      (liminf (normalizedRootCount ξ {x | 1 < |x|}) atTop = 0 ∧
        limsup (normalizedRootCount ξ {x | 1 < |x|}) atTop = kacCriticalLevel) := by
  filter_upwards [iidKac_liminf_eq_of_finite_absolute_exponential_moment hExp hme hsq,
    iidKac_limsup_eq_of_finite_absolute_exponential_moment hExp hme hsq] with ξ hlo hhi
  exact ⟨⟨hlo.1,hhi.2⟩,⟨hlo.2,hhi.1⟩⟩

end KacLimitSet2611

