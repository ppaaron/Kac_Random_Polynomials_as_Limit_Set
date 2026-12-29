import KacLimitSet2611.KacPowerInnerAndEndpoints
import KacLimitSet2611.MeasurableKacRootCounts

/-! The inner strong law on the original coefficient product space. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace KacLimitSet2611

theorem measurable_normalizedRootCount_Icc (n : ℕ) (a b : ℝ) :
    Measurable (fun ξ : ℕ → ℝ => normalizedRootCount ξ (Icc a b) n) :=
  ((Measurable.of_discrete : Measurable (fun k : ℕ => (k:ℝ))).comp
    (measurable_realRootCount_kacPolynomial_of_isCompact n isCompact_Icc)).div_const _

theorem iidKac_ae_inner_strong_law_of_finite_absolute_exponential_moment
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hExp : HasAbsoluteExponentialMoment ν) (hme : (∫ x : ℝ, x ∂ν) = 0)
    (hsq : (∫ x : ℝ, x^2 ∂ν) = 1) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      Tendsto (normalizedRootCount ξ (Icc (-1:ℝ) 1)) atTop (𝓝 (1/Real.pi)) := by
  obtain ⟨μ,hμ,X,G,hX,hG,hinterval⟩ := exists_kacPowerIntervalApproximation hExp hme hsq
  letI : IsProbabilityMeasure μ := hμ
  let F (n : ℕ) (ξ : ℕ → ℝ) := normalizedRootCount ξ (Icc (-1:ℝ) 1) n
  have hm (n : ℕ) : Measurable (F n) := measurable_normalizedRootCount_Icc n (-1) 1
  have hset : MeasurableSet {ξ : ℕ → ℝ | Tendsto (fun n => F n ξ) atTop (𝓝 (1/Real.pi))} :=
    measurableSet_tendsto_fun (f:=F) hm (g:=fun _ => 1/Real.pi) measurable_const
  have hp : ∀ᵐ ω ∂μ, Tendsto (fun n => F n (X ω)) atTop (𝓝 (1/Real.pi)) :=
    (ae_kac_inner_and_reciprocal_endpoints_of_power_intervals hExp hsq X G hX hG hinterval).mono
      (fun _ h => h.1)
  have hpush := (ae_map_iff hX.measurable.aemeasurable hset).mpr hp
  rwa [hX.map_eq] at hpush

end KacLimitSet2611

