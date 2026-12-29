import KacLimitSet2611.GaussianCoefficientL2
import KacLimitSet2611.SechHilbertSeries

/-! The stationary sech process constructed as the L2 sum of the actual coefficient
series. Each fixed parameter has a measurable representative; this file does not
assert a common continuous or analytic sample-path version. -/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace

namespace KacLimitSet2611

noncomputable def gaussianSechPartialL2 (N : ℕ) (u : ℝ) : Lp ℝ 2 gaussianCoefficientMeasure :=
  sechHilbertPartial gaussianCoefficientL2 N u

noncomputable def gaussianSechL2 (u : ℝ) : Lp ℝ 2 gaussianCoefficientMeasure :=
  sechHilbertSeries gaussianCoefficientL2 u

noncomputable def gaussianSechProcess (u : ℝ) (ω : ℕ → ℝ) : ℝ := gaussianSechL2 u ω

theorem tendsto_gaussianSechPartialL2 (u : ℝ) :
    Tendsto (fun N => gaussianSechPartialL2 N u) atTop (𝓝 (gaussianSechL2 u)) :=
  tendsto_sechHilbertPartial gaussianCoefficientL2 gaussianCoefficientL2_orthonormal u

theorem gaussianSechPartialL2_ae (N : ℕ) (u : ℝ) :
    gaussianSechPartialL2 N u =ᵐ[gaussianCoefficientMeasure]
      fun ω => ∑ n ∈ range N, sechFeature n u * gaussianCoefficient n ω := by
  filter_upwards [l2_weighted_finset_sum_ae (range N) (fun n => sechFeature n u) gaussianCoefficientL2,
    (Finset.eventually_all (range N)).mpr (fun n _ => gaussianCoefficientL2_ae n)] with ω hs hc
  change (∑ n ∈ range N, sechFeature n u • gaussianCoefficientL2 n :
    Lp ℝ 2 gaussianCoefficientMeasure) ω = _
  rw [hs]
  exact sum_congr rfl (fun n hn => by rw [hc n hn])

theorem measurable_gaussianSechProcess (u : ℝ) : Measurable (gaussianSechProcess u) :=
  (Lp.stronglyMeasurable (gaussianSechL2 u)).measurable

theorem memLp_gaussianSechProcess (u : ℝ) :
    MemLp (gaussianSechProcess u) 2 gaussianCoefficientMeasure := Lp.memLp _

theorem gaussianSechProcess_mean (u : ℝ) :
    (∫ ω, gaussianSechProcess u ω ∂gaussianCoefficientMeasure) = 0 := by
  rw [show gaussianSechProcess u = (gaussianSechL2 u : (ℕ → ℝ) → ℝ) from rfl,
    l2_integral_eq_inner_one]
  apply inner_sechHilbertSeries_eq_zero gaussianCoefficientL2 gaussianCoefficientL2_orthonormal
  intro n
  rw [← l2_integral_eq_inner_one, gaussianCoefficientL2_mean]

theorem gaussianSechL2_inner (u v : ℝ) :
    ⟪gaussianSechL2 u, gaussianSechL2 v⟫ = (Real.cosh (u-v))⁻¹ :=
  inner_sechHilbertSeries gaussianCoefficientL2 gaussianCoefficientL2_orthonormal u v

theorem gaussianSechProcess_covariance (u v : ℝ) :
    covariance (gaussianSechProcess u) (gaussianSechProcess v) gaussianCoefficientMeasure =
      (Real.cosh (u-v))⁻¹ := by
  change covariance (gaussianSechL2 u) (gaussianSechL2 v) gaussianCoefficientMeasure = _
  rw [l2_covariance_eq, gaussianSechL2_inner]
  change _ - (∫ ω, gaussianSechProcess u ω ∂gaussianCoefficientMeasure) *
    (∫ ω, gaussianSechProcess v ω ∂gaussianCoefficientMeasure) = _
  rw [gaussianSechProcess_mean, zero_mul, sub_zero]

theorem gaussianSechProcess_variance (u : ℝ) :
    variance (gaussianSechProcess u) gaussianCoefficientMeasure = 1 := by
  rw [← covariance_self (memLp_gaussianSechProcess u).aemeasurable,
    gaussianSechProcess_covariance, sub_self, Real.cosh_zero, inv_one]

theorem gaussianSechProcess_second_moment (u : ℝ) :
    (∫ ω, (gaussianSechProcess u ω)^2 ∂gaussianCoefficientMeasure) = 1 := by
  rw [← variance_of_integral_eq_zero (memLp_gaussianSechProcess u).aemeasurable
    (gaussianSechProcess_mean u), gaussianSechProcess_variance]

theorem gaussianSechL2_norm (u : ℝ) : ‖gaussianSechL2 u‖ = 1 :=
  norm_sechHilbertSeries gaussianCoefficientL2 gaussianCoefficientL2_orthonormal u

end KacLimitSet2611
