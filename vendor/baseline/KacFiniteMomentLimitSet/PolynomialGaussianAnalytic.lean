import KacFiniteMomentLimitSet.FilteredGaussianProcess
import KacLimitSet2611.GaussianComplexSeries
import KacFiniteMomentLimitSet.ComplexKacKernel

set_option autoImplicit false

open MeasureTheory ProbabilityTheory KacLimitSet2611 Polynomial Filter
open scoped Topology ENNReal

namespace KacFiniteMomentLimitSet

theorem polynomial_weighted_radius_summable (ω : ℕ → ℝ)
    (hω : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => ‖ω n‖ * r ^ n))
    (P : ℝ[X]) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    Summable (fun n : ℕ => ‖P.eval (n : ℝ) * ω n‖ * r ^ n) := by
  let R : ℝ := (r + 1) / 2
  have hR : 0 < R := by dsimp only [R]; linarith only [hr]
  have hrR : r < R := by dsimp only [R]; linarith only [hr₁]
  have hR₁ : R < 1 := by dsimp only [R]; linarith only [hr₁]
  have hRatio : |r / R| < 1 := by
    rw [abs_of_nonneg (div_nonneg hr hR.le), div_lt_one hR]
    exact hrR
  have hPoly := summable_abs_polynomial_geometric P hRatio
  let C : ℝ := ∑' n : ℕ, |P.eval (n : ℝ) * (r / R) ^ n|
  have hCoeff (n : ℕ) : |P.eval (n : ℝ) * (r / R) ^ n| ≤ C :=
    hPoly.le_tsum n (fun _ _ => abs_nonneg _)
  apply ((hω R hR.le hR₁).mul_left C).of_nonneg_of_le
    (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr n))
  intro n
  have hPower : r ^ n = (r / R) ^ n * R ^ n := by rw [← mul_pow, div_mul_cancel₀ _ hR.ne']
  rw [norm_mul, Real.norm_eq_abs, hPower]
  have hPabs : |P.eval (n : ℝ) * (r / R) ^ n| = |P.eval (n : ℝ)| * (r / R) ^ n := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (div_nonneg hr hR.le) n)]
  have hCoeffn := hCoeff n
  rw [hPabs] at hCoeffn
  have hMul := mul_le_mul_of_nonneg_right hCoeffn (mul_nonneg (norm_nonneg (ω n)) (pow_nonneg hR.le n))
  nlinarith only [hMul]

theorem polynomialGaussian_allRadii_ae :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ P : ℝ[X], ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun n : ℕ => ‖P.eval (n : ℝ) * ω n‖ * r ^ n) := by
  filter_upwards [gaussianCoefficient_allRadii_ae] with ω hω
  exact fun P _ hr hr₁ => polynomial_weighted_radius_summable ω hω P hr hr₁

noncomputable def filteredComplexPowerSeries (P : ℝ[X]) (ω : ℕ → ℝ) (z : ℂ) : ℂ :=
  gaussianComplexPowerSeries (fun n => P.eval (n : ℝ) * ω n) z

theorem filteredComplexPowerSeries_analytic_ae :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ P : ℝ[X],
      AnalyticOnNhd ℂ (filteredComplexPowerSeries P ω) (Metric.ball 0 1) := by
  filter_upwards [polynomialGaussian_allRadii_ae] with ω hω
  intro P
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n => ((P.eval (n : ℝ) * ω n : ℝ) : ℂ))
  have hfun : filteredComplexPowerSeries P ω = p.sum := by
    funext z
    simpa only [p, filteredComplexPowerSeries, gaussianComplexPowerSeries, smul_eq_mul] using
      (FormalMultilinearSeries.ofScalars_sum_eq (fun n => ((P.eval (n : ℝ) * ω n : ℝ) : ℂ)) z).symm
  have hrad : 1 ≤ p.radius := by
    apply ENNReal.le_of_forall_nnreal_lt
    intro r hr
    apply FormalMultilinearSeries.le_radius_of_summable
    have hr₁ : (r : ℝ) < 1 := by exact_mod_cast hr
    simpa only [p, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real] using hω P r r.coe_nonneg hr₁
  rw [hfun]
  intro z hz
  apply (p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hrad)).analyticAt_of_mem
  have hef : z ∈ Metric.eball (0 : ℂ) (1 : ℝ≥0∞) := by
    change edist z 0 < 1
    rw [edist_dist, ENNReal.ofReal_lt_one]
    exact hz
  exact lt_of_lt_of_le hef hrad

noncomputable def filteredGaussianRaw (P : ℝ[X]) (ω : ℕ → ℝ) (z : ℂ) : ℂ :=
  filteredComplexPowerSeries P ω (Complex.tanh z)

theorem filteredGaussianRaw_analytic_ae :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ P : ℝ[X], ∀ z : ℂ,
      0 ≤ z.re → |z.im| ≤ 1 / 4 → AnalyticAt ℂ (filteredGaussianRaw P ω) z := by
  filter_upwards [filteredComplexPowerSeries_analytic_ae] with ω hω
  intro P z hz hzi
  have hTanh : AnalyticAt ℂ Complex.tanh z :=
    Complex.analyticAt_sinh.div Complex.analyticAt_cosh (complex_cosh_strip_ne_zero hz hzi)
  have hInside : Complex.tanh z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    exact complex_tanh_strip_lt_one hz hzi
  exact (hω P _ hInside).comp (f := Complex.tanh) (x := z) hTanh

noncomputable def filteredGaussianProcess (P : ℝ[X]) (u : ℝ) (ω : ℕ → ℝ) : ℝ :=
  gaussianPowerSeries (fun n => P.eval (n : ℝ) * ω n) (Real.tanh u) /
    Real.sqrt (filteredGaussianVariance P u)

theorem filteredGaussianRaw_ofReal (P : ℝ[X]) (u : ℝ) (ω : ℕ → ℝ) :
    filteredGaussianRaw P ω (u : ℂ) =
      (gaussianPowerSeries (fun n => P.eval (n : ℝ) * ω n) (Real.tanh u) : ℂ) := by
  unfold filteredGaussianRaw filteredComplexPowerSeries
  rw [← Complex.ofReal_tanh, gaussianComplexPowerSeries_ofReal]

theorem filteredGaussianProcess_ae_eq_L2 (P : ℝ[X]) (u : ℝ) :
    filteredGaussianProcess P u =ᵐ[gaussianCoefficientMeasure] filteredGaussianProcessL2 P u := by
  filter_upwards [filteredGaussianProcessL2_ae_hasSum P u] with ω hω
  rw [← hω.tsum_eq]
  unfold filteredGaussianProcess gaussianPowerSeries
  rw [← tsum_div_const]
  apply tsum_congr
  intro n
  unfold filteredGaussianWeight
  ring

theorem filteredGaussianProcess_isGaussian (P : ℝ[X]) :
    IsGaussianProcess (filteredGaussianProcess P) gaussianCoefficientMeasure := by
  constructor
  intro I
  apply (filteredGaussianProcessL2_finiteJoint (fun _ : I => P) (fun i => (i : ℝ))).congr
  filter_upwards [ae_all_iff.mpr (fun i : I => filteredGaussianProcess_ae_eq_L2 P i)] with ω hω
  exact funext (fun i => (hω i).symm)

end KacFiniteMomentLimitSet
