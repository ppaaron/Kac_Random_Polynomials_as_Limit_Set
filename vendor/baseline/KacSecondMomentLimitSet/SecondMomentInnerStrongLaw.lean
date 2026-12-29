import KacSecondMomentLimitSet.SecondMomentInnerTolerance

set_option autoImplicit false

open MeasureTheory Filter Set KacLimitSet2611
open scoped Topology

namespace KacSecondMomentLimitSet

theorem second_moment_inner_strong_law
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, InnerConclusion ξ := by
  have hAll := ae_all_iff.mpr (fun k : ℕ => second_moment_inner_tolerance_ae hM hMean hSecond
    (show 0 < 1 / ((k : ℝ) + 1) by positivity))
  filter_upwards [hAll] with ξ hξ
  rw [InnerConclusion, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hξ k] with n hn
  rw [Real.dist_eq]
  exact hn.trans_lt hk

end KacSecondMomentLimitSet
