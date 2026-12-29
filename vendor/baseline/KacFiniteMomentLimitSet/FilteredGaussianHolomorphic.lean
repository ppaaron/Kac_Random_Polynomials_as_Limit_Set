import KacFiniteMomentLimitSet.PolynomialGaussianAnalytic
import KacFiniteMomentLimitSet.GaussianPolynomialKernel
import Mathlib.Analysis.Complex.SqrtDeriv

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611
open scoped ENNReal

namespace KacFiniteMomentLimitSet

theorem complexPowerSeries_analytic_of_radii (a : ℕ → ℝ)
    (ha : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => ‖a n‖ * r ^ n)) :
    AnalyticOnNhd ℂ (gaussianComplexPowerSeries a) (Metric.ball 0 1) := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n => (a n : ℂ))
  have hfun : gaussianComplexPowerSeries a = p.sum := by
    funext z
    simpa only [p, gaussianComplexPowerSeries, smul_eq_mul] using
      (FormalMultilinearSeries.ofScalars_sum_eq (fun n => (a n : ℂ)) z).symm
  have hrad : 1 ≤ p.radius := by
    apply ENNReal.le_of_forall_nnreal_lt
    intro r hr
    apply FormalMultilinearSeries.le_radius_of_summable
    have hr₁ : (r : ℝ) < 1 := by exact_mod_cast hr
    simpa only [p, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real] using ha r r.coe_nonneg hr₁
  rw [hfun]
  intro z hz
  apply (p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hrad)).analyticAt_of_mem
  have hef : z ∈ Metric.eball (0 : ℂ) (1 : ℝ≥0∞) := by
    change edist z 0 < 1
    rw [edist_dist, ENNReal.ofReal_lt_one]
    exact hz
  exact lt_of_lt_of_le hef hrad

noncomputable def filteredComplexVariance (P : ℝ[X]) (z : ℂ) : ℂ :=
  gaussianComplexPowerSeries (fun n => P.eval (n : ℝ) ^ 2) (Complex.tanh z ^ 2)

theorem filteredComplexVariance_analytic (P : ℝ[X]) {z : ℂ}
    (hz : 0 ≤ z.re) (hzi : |z.im| ≤ 1 / 4) : AnalyticAt ℂ (filteredComplexVariance P) z := by
  have hRadii : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n : ℕ => ‖P.eval (n : ℝ) ^ 2‖ * r ^ n) := by
    intro r hr hr₁
    have hOne : ∀ s : ℝ, 0 ≤ s → s < 1 → Summable (fun n : ℕ => ‖(1 : ℝ)‖ * s ^ n) := by
      intro s hs hs₁
      simpa only [norm_one, one_mul] using summable_geometric_of_lt_one hs hs₁
    have h := polynomial_weighted_radius_summable (fun _ => 1) hOne (P * P) hr hr₁
    simpa only [eval_mul, mul_one, pow_two] using h
  have hTanh : AnalyticAt ℂ Complex.tanh z :=
    Complex.analyticAt_sinh.div Complex.analyticAt_cosh (complex_cosh_strip_ne_zero hz hzi)
  have hInside : Complex.tanh z ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (complex_tanh_strip_lt_one hz hzi) (by norm_num : (2 : ℕ) ≠ 0)
  exact (complexPowerSeries_analytic_of_radii _ hRadii _ hInside).comp
    (f := fun w : ℂ => Complex.tanh w ^ 2) (x := z) (hTanh.pow 2)

theorem filteredComplexVariance_ofReal (P : ℝ[X]) (u : ℝ) :
    filteredComplexVariance P (u : ℂ) = (filteredGaussianVariance P u : ℂ) := by
  unfold filteredComplexVariance
  rw [← Complex.ofReal_tanh, ← Complex.ofReal_pow, gaussianComplexPowerSeries_ofReal]
  rfl

noncomputable def filteredGaussianComplexProcess (P : ℝ[X]) (ω : ℕ → ℝ) (z : ℂ) : ℂ :=
  filteredGaussianRaw P ω z / Complex.sqrt (filteredComplexVariance P z)

theorem filteredGaussianComplexProcess_ofReal (P : ℝ[X]) (u : ℝ) (ω : ℕ → ℝ) :
    filteredGaussianComplexProcess P ω (u : ℂ) = (filteredGaussianProcess P u ω : ℂ) := by
  unfold filteredGaussianComplexProcess
  rw [filteredGaussianRaw_ofReal, filteredComplexVariance_ofReal,
    Complex.sqrt_of_nonneg (by exact_mod_cast filteredGaussianVariance_nonneg P u)]
  rw [Complex.ofReal_re, ← Complex.ofReal_div]
  rfl

theorem filteredGaussianComplexProcess_analytic_real_ae :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ P : ℝ[X], P ≠ 0 → ∀ u : ℝ, 2 ≤ u →
      AnalyticAt ℂ (filteredGaussianComplexProcess P ω) (u : ℂ) := by
  filter_upwards [filteredGaussianRaw_analytic_ae] with ω hω
  intro P hP u hu
  have hu₀ : 0 ≤ (u : ℂ).re := by simpa only [Complex.ofReal_re] using (by linarith only [hu] : (0 : ℝ) ≤ u)
  have hui : |(u : ℂ).im| ≤ (1 : ℝ) / 4 := by simp
  have hV := filteredGaussianVariance_positive hP hu
  have hSlit : filteredComplexVariance P (u : ℂ) ∈ Complex.slitPlane := by
    rw [filteredComplexVariance_ofReal]
    exact Complex.ofReal_mem_slitPlane.mpr hV
  have hSqrt := (Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane) _ hSlit
  have hSqrt₁ : AnalyticAt ℂ (fun z => Complex.sqrt (filteredComplexVariance P z)) (u : ℂ) :=
    hSqrt.comp (f := filteredComplexVariance P) (x := (u : ℂ)) (filteredComplexVariance_analytic P hu₀ hui)
  have hSqrtNe : Complex.sqrt (filteredComplexVariance P (u : ℂ)) ≠ 0 := by
    rw [filteredComplexVariance_ofReal, Complex.sqrt_of_nonneg (by exact_mod_cast hV.le), Complex.ofReal_re]
    exact_mod_cast (Real.sqrt_pos.mpr hV).ne'
  exact (hω P _ hu₀ hui).div hSqrt₁ hSqrtNe

set_option backward.isDefEq.respectTransparency false in
theorem filteredGaussianProcess_analytic_real_ae :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ P : ℝ[X], P ≠ 0 → ∀ u : ℝ, 2 ≤ u →
      AnalyticAt ℝ (fun t => filteredGaussianProcess P t ω) u := by
  filter_upwards [filteredGaussianComplexProcess_analytic_real_ae] with ω hω
  intro P hP u hu
  letI : IsScalarTower ℝ ℂ ℂ := IsScalarTower.right
  have hOfReal : AnalyticAt ℝ (fun t : ℝ => (t : ℂ)) u := Complex.ofRealCLM.analyticAt u
  have hRestricted : AnalyticAt ℝ (filteredGaussianComplexProcess P ω) (u : ℂ) :=
    (hω P hP u hu).restrictScalars (𝕜 := ℝ)
  have hComplex : AnalyticAt ℝ (fun t : ℝ => filteredGaussianComplexProcess P ω (t : ℂ)) u :=
    hRestricted.comp (f := fun t : ℝ => (t : ℂ)) (x := u) hOfReal
  have hRe : AnalyticAt ℝ Complex.re (filteredGaussianComplexProcess P ω (u : ℂ)) :=
    Complex.reCLM.analyticAt _
  have h := hRe.comp (f := fun t : ℝ => filteredGaussianComplexProcess P ω (t : ℂ)) (x := u) hComplex
  simpa only [filteredGaussianComplexProcess_ofReal, Complex.ofReal_re] using h

end KacFiniteMomentLimitSet
