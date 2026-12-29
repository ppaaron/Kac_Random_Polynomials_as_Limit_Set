import KacSecondMomentLimitSet.SecondMomentExteriorClusterPoints
import KacSecondMomentLimitSet.SecondMomentExteriorUpper
import KacFiniteMomentLimitSet.DenseLimitSet

set_option autoImplicit false

open MeasureTheory Filter Set KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

theorem second_moment_exterior_limit_set {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hM : FiniteSecondMoment ν) (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x^2 ∂ν) = 1) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, KacSecondMomentLimitSet.ExteriorConclusion ξ := by
  have hRat (q : ℚ) : ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      0 < (q : ℝ) → (q : ℝ) < Cstar →
        MapClusterPt (q : ℝ) atTop (normalizedRootCount ξ {x | 1 < |x|}) := by
    by_cases hq : 0 < (q : ℝ) ∧ (q : ℝ) < Cstar
    · filter_upwards [second_moment_exterior_cluster_point hM hMean hSecond hq.1 hq.2] with ξ hξ
      exact fun _ _ => hξ
    · exact ae_of_all _ (fun _ h₀ h₁ => (hq ⟨h₀,h₁⟩).elim)
  filter_upwards [upper_control_on_one_event (second_moment_exterior_upper_control hM hMean hSecond),
    ae_all_iff.mpr hRat] with ξ hUpper hTargets
  exact hasInterval_of_rational_targets Cstar_pos (normalizedRootCount_nonneg ξ _) hUpper hTargets

end KacSecondMomentLimitSet
