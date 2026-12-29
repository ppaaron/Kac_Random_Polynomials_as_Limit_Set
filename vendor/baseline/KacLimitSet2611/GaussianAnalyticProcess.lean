import KacLimitSet2611.GaussianPowerSeries
import KacLimitSet2611.GaussianSechLaw

/-! A jointly measurable version of the actual Gaussian series, with a common
probability-one event of real analytic sample paths. It is a modification of the
L2 process at each parameter, and hence has the same finite-dimensional laws. -/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace KacLimitSet2611

noncomputable def gaussianAnalyticProcess (u : ℝ) (ω : ℕ → ℝ) : ℝ :=
  limUnder atTop (fun N => ∑ n ∈ range N, sechFeature n u * ω n)

theorem measurable_gaussianAnalyticProcess_joint :
    Measurable (fun p : ℝ × (ℕ → ℝ) => gaussianAnalyticProcess p.1 p.2) := by
  have hm : ∀ N : ℕ, StronglyMeasurable
      (fun p : ℝ × (ℕ → ℝ) => ∑ n ∈ range N, sechFeature n p.1 * p.2 n) := by
    intro N
    apply Measurable.stronglyMeasurable
    apply Finset.measurable_sum
    intro n _
    exact ((continuous_sechFeature n).measurable.comp measurable_fst).mul
      ((measurable_pi_apply n).comp measurable_snd)
  exact (StronglyMeasurable.limUnder hm).measurable

theorem measurable_gaussianAnalyticProcess (u : ℝ) : Measurable (gaussianAnalyticProcess u) := by
  exact Measurable.comp (g := fun p : ℝ × (ℕ → ℝ) => gaussianAnalyticProcess p.1 p.2)
    (f := fun ω : ℕ → ℝ => (u,ω)) measurable_gaussianAnalyticProcess_joint
    (measurable_const.prodMk measurable_id)

theorem gaussianAnalyticProcess_ae (u : ℝ) :
    gaussianAnalyticProcess u =ᵐ[gaussianCoefficientMeasure] gaussianSechProcess u := by
  filter_upwards [gaussianSechSeries_ae_hasSum u] with ω hω
  exact hω.tendsto_sum_nat.limUnder_eq

theorem gaussianAnalyticProcess_isGaussian :
    IsGaussianProcess gaussianAnalyticProcess gaussianCoefficientMeasure :=
  gaussianSechProcess_isGaussian.congr (fun u => (gaussianAnalyticProcess_ae u).symm)

theorem gaussianAnalyticProcess_standardLaw (u : ℝ) :
    HasLaw (gaussianAnalyticProcess u) (gaussianReal 0 1) gaussianCoefficientMeasure :=
  (gaussianSechProcess_standardLaw u).congr (gaussianAnalyticProcess_ae u)

theorem gaussianAnalyticProcess_mean (u : ℝ) :
    (∫ ω, gaussianAnalyticProcess u ω ∂gaussianCoefficientMeasure) = 0 :=
  (integral_congr_ae (gaussianAnalyticProcess_ae u)).trans (gaussianSechProcess_mean u)

theorem gaussianAnalyticProcess_covariance (u v : ℝ) :
    covariance (gaussianAnalyticProcess u) (gaussianAnalyticProcess v) gaussianCoefficientMeasure =
      (Real.cosh (u-v))⁻¹ := by
  rw [← gaussianSechProcess_covariance u v]
  unfold covariance
  rw [integral_congr_ae (gaussianAnalyticProcess_ae u),
    integral_congr_ae (gaussianAnalyticProcess_ae v)]
  apply integral_congr_ae
  filter_upwards [gaussianAnalyticProcess_ae u, gaussianAnalyticProcess_ae v] with ω hu hv
  rw [hu,hv]

theorem gaussianAnalyticProcess_powerSeries_ae :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ u : ℝ,
      gaussianAnalyticProcess u ω = (Real.cosh u)⁻¹ * gaussianPowerSeries ω (Real.tanh u) := by
  filter_upwards [gaussianPowerSeries_absolute_ae] with ω hω
  intro u
  have h := ((hω (Real.tanh u) (Real.abs_tanh_lt_one u)).of_norm.hasSum).mul_left
    (Real.cosh u)⁻¹
  have hs : HasSum (fun n => sechFeature n u * ω n)
      ((Real.cosh u)⁻¹ * gaussianPowerSeries ω (Real.tanh u)) := by
    convert h using 1
    funext n
    unfold sechFeature
    ring
  exact hs.tendsto_sum_nat.limUnder_eq

theorem analyticAt_real_tanh (u : ℝ) : AnalyticAt ℝ Real.tanh u := by
  have h := (Real.analyticAt_sinh (x := u)).div Real.analyticAt_cosh (Real.cosh_pos u).ne'
  convert h using 1
  funext x
  exact Real.tanh_eq_sinh_div_cosh x

theorem gaussianAnalyticProcess_analytic_ae :
    ∀ᵐ ω ∂gaussianCoefficientMeasure,
      AnalyticOnNhd ℝ (fun u => gaussianAnalyticProcess u ω) Set.univ := by
  filter_upwards [gaussianAnalyticProcess_powerSeries_ae, gaussianPowerSeries_analytic_ae] with ω he ha
  have hfun : (fun u => gaussianAnalyticProcess u ω) =
      (fun u => (Real.cosh u)⁻¹ * gaussianPowerSeries ω (Real.tanh u)) := funext he
  rw [hfun]
  intro u _
  exact ((Real.analyticAt_cosh (x := u)).inv (Real.cosh_pos u).ne').mul
    ((ha (Real.tanh u) (Real.abs_tanh_lt_one u)).comp (analyticAt_real_tanh u))

theorem gaussianAnalyticProcess_continuous_ae :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, Continuous (fun u => gaussianAnalyticProcess u ω) :=
  gaussianAnalyticProcess_analytic_ae.mono (fun _ h => h.continuous)

end KacLimitSet2611
