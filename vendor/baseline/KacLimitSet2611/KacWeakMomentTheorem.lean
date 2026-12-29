import KacLimitSet2611.KacPositiveVarianceLowerLimits
import KacLimitSet2611.KacWeakMomentUpperLowerBound

/-! Theorem 1.1 for distinct real roots of centered i.i.d. Kac polynomials.
The whole-line upper limit is taken in the extended nonnegative reals. -/
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KacLimitSet2611

theorem iidKac_ae_inner_strong_law_of_finite_absolute_moment_of_positive_second_moment
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hme : (∫ x : ℝ,x ∂ν)=0)
    (hsq : 0 < ∫ x : ℝ,x^2 ∂ν)
    {δ : ℝ} (hδ : 0<δ) (hMoment : Integrable (fun x : ℝ => |x|^(2+δ)) ν) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      Tendsto (normalizedRootCount ξ (Icc (-1:ℝ) 1)) atTop (𝓝 (1/Real.pi)) := by
  refine iidKac_ae_of_variance_rescaling hme hsq hδ hMoment ?_ ?_
  · intro a ha ξ h
    simpa only [normalizedRootCount_scale_coefficients ξ ha] using h
  · intro ν₁ _ hm₁ hv₁ hM₁
    exact iidKac_ae_inner_strong_law_of_finite_absolute_moment hm₁ hv₁ hδ hM₁

/-- Both exact lower limits, the whole-line upper-limit lower bound, and
failure of convergence hold on a single event of probability one. -/
theorem iidKac_theorem_one_one
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hme : (∫ x : ℝ,x ∂ν)=0)
    (hsq : 0 < ∫ x : ℝ,x^2 ∂ν)
    {δ : ℝ} (hδ : 0<δ) (hMoment : Integrable (fun x : ℝ => |x|^(2+δ)) ν) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      liminf (normalizedRootCount ξ univ) atTop=1/Real.pi ∧
      liminf (normalizedRootCount ξ {x | 1 < |x|}) atTop=0 ∧
      ENNReal.ofReal (2/Real.pi) ≤
        limsup (fun n => ENNReal.ofReal (normalizedRootCount ξ univ n)) atTop ∧
      ¬∃ c : ℝ, Tendsto (normalizedRootCount ξ univ) atTop (𝓝 c) := by
  have hI := iidKac_ae_inner_strong_law_of_finite_absolute_moment_of_positive_second_moment
    hme hsq hδ hMoment
  filter_upwards [iidKac_liminf_eq_of_finite_absolute_moment_of_positive_second_moment
    hme hsq hδ hMoment,ae_frequently_kac_total_ge_of_inner_strong_law hI] with ξ hlo hfreq
  exact ⟨hlo.1,hlo.2,kac_total_extended_limsup_ge_of_frequently_ge hfreq,
    kac_total_not_convergent_of_liminf_and_frequently_ge hlo.1 hfreq⟩

end KacLimitSet2611
