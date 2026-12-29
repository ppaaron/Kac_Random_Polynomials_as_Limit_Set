import KacLimitSet2611.KacPowerForwardC1
import KacLimitSet2611.KacPowerEndpointCounts
import KacLimitSet2611.KacInnerStrongLawFromStrip
import KacLimitSet2611.KacBilateralBlockRates

/-! The power-block coupling gives the complete inner strong law and
negligibility of the reciprocal endpoints. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace KacLimitSet2611

theorem ae_iidCoefficient_exists_ne_zero_of_secondMoment
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsq : (∫ x : ℝ,x^2 ∂ν)=1) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∃ j, ξ j≠0 := by
  have hsec : (∫ ξ, (ξ 0)^2 ∂iidCoefficientMeasure ν)=1 := by
    have hm : AEStronglyMeasurable (fun x : ℝ => x^2) ν := (continuous_pow 2).aestronglyMeasurable
    exact ((iidCoefficient_hasLaw ν 0).integral_comp hm).trans hsq
  exact ae_exists_nonzero_of_iid (μ := iidCoefficientMeasure ν)
    (fun j => measurable_pi_apply j) (iidCoefficient_independent ν)
    (fun j => (iidCoefficient_hasLaw ν j).identDistrib (iidCoefficient_hasLaw ν 0))
    (measure_nonzero_ne_zero_of_integral_sq_eq_one hsec)

theorem ae_kac_inner_and_reciprocal_endpoints_of_power_intervals
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hExp : HasAbsoluteExponentialMoment ν) (hsq : (∫ x : ℝ,x^2 ∂ν)=1)
    (ξ : Ω → ℕ → ℝ) (g : Ω → ℤ → ℝ)
    (hξ : MeasurePreserving ξ μ (iidCoefficientMeasure ν))
    (hg : MeasurePreserving g μ gaussianBilateralMeasure)
    (hPow : ∀ᵐ ω ∂μ, KacPowerIntervalApproximation (ξ ω) (gaussianForwardCoefficients (g ω))) :
    ∀ᵐ ω ∂μ, Tendsto (normalizedRootCount (ξ ω) (Icc (-1:ℝ) 1)) atTop (𝓝 (1/Real.pi)) ∧
      Tendsto (fun n : ℕ => (kacEndpointRootCount n (reverseKacCoefficients n (ξ ω)):ℝ)/
        Real.log (n:ℝ)) atTop (𝓝 0) := by
  let G := gaussianForwardCoefficients ∘ g
  have hG : MeasurePreserving G μ gaussianCoefficientMeasure := gaussianForwardCoefficients_preserving.comp hg
  have hNZ := hξ.quasiMeasurePreserving.ae (ae_iidCoefficient_exists_ne_zero_of_secondMoment hsq)
  have he := ae_kacEndpointCounts_div_log_tendsto_zero_of_power_intervals ξ g hg
    (C:=2) (η:=1/65536) (by norm_num) hPow
  have hp : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ σ : ℝ, |σ|=1 →
      |kacSignedPrefixDifference (ξ ω) (G ω) σ n|≤2*(n:ℝ)^(1/2-1/65536:ℝ) := by
    filter_upwards [hPow] with ω hω
    filter_upwards [hω] with n hn σ hσ
    have h := hn 0 n (Nat.zero_le _) le_rfl σ hσ
    rwa [kacSignedIntervalDifference_zero_eq_prefix] at h
  have hstrip := ae_kacForward_symmetric_integer_strip_count_comparison_at_rate ξ G hG
    (q:=1/131072) (by norm_num)
    (fun σ hσ => ae_kacForwardUnitC1Approximation_of_power_prefix ξ G hG hp hσ) hNZ
  obtain ⟨A,hA,hcoef⟩ := ae_iidCoefficient_log_envelope hExp
  have hI := ae_kac_inner_strong_law_of_strip_comparison ξ G hG hstrip
    (he.mono (fun _ h => h.1)) hNZ hA (hξ.quasiMeasurePreserving.ae hcoef)
  filter_upwards [hI,he] with ω hIω heω
  exact ⟨hIω,heω.2⟩

end KacLimitSet2611

