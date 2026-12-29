import KacLimitSet2611.NoDoubleZero
import KacLimitSet2611.GaussianSmallBall
import KacLimitSet2611.GaussianZeroSeriesBridge

/-! Simplicity of all real zeros on a common full-probability event. -/

open MeasureTheory Set

namespace KacLimitSet2611

theorem gaussianRegularProcess_simple_zeros_ae :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ u : ℝ,
      gaussianRegularProcess u ω = 0 → deriv (fun t => gaussianRegularProcess t ω) u ≠ 0 := by
  apply ae_no_double_zero_real gaussianCoefficientMeasure gaussianRegularProcess
    (2 * (Real.sqrt (2 * Real.pi))⁻¹) (by positivity)
    (fun ω => (gaussianRegularProcess_analytic ω).contDiff)
  intro u ε hε
  simpa only [Real.norm_eq_abs] using gaussianRegularProcess_smallBall u ε hε

theorem gaussianRegularProcess_zero_order_one_ae :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ u : ℝ,
      gaussianRegularProcess u ω = 0 →
        analyticOrderAt (fun t => gaussianRegularProcess t ω) u = 1 := by
  filter_upwards [gaussianRegularProcess_simple_zeros_ae] with ω hω
  intro u hu
  exact (gaussianRegularProcess_analytic ω u (mem_univ u)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    hu (hω u hu)

theorem gaussianAnalyticProcess_simple_zeros_ae :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ u : ℝ,
      gaussianAnalyticProcess u ω = 0 → deriv (fun t => gaussianAnalyticProcess t ω) u ≠ 0 := by
  filter_upwards [gaussianRegularProcess_simple_zeros_ae, gaussianRegularProcess_ae_path] with ω hs he
  have he' : (fun t => gaussianRegularProcess t ω) = fun t => gaussianAnalyticProcess t ω :=
    funext he
  intro u hu
  rw [← he']
  exact hs u ((he u).trans hu)

theorem gaussianPowerSeries_simple_zeros_ae :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ x : ℝ, |x| < 1 →
      gaussianPowerSeries ω x = 0 → deriv (gaussianPowerSeries ω) x ≠ 0 := by
  filter_upwards [gaussianRegularProcess_simple_zeros_ae, gaussianRegularProcess_powerSeries_ae,
    gaussianPowerSeries_analytic_ae] with ω hs he ha
  intro x hx hzero hderiv
  let u := Real.artanh x
  have hu : Real.tanh u = x := Real.tanh_artanh (abs_lt.mp hx)
  have hZu : gaussianRegularProcess u ω = 0 := by rw [he u, hu, hzero, mul_zero]
  have hF : HasDerivAt (gaussianPowerSeries ω) 0 (Real.tanh u) := by
    rw [hu, ← hderiv]
    exact (ha x hx).differentiableAt.hasDerivAt
  have hT := (analyticAt_real_tanh u).differentiableAt.hasDerivAt
  have hS := (Real.hasDerivAt_cosh u).inv (Real.cosh_pos u).ne'
  have hmul := (hS.mul (hF.comp u hT)).deriv
  have heq : (fun t => gaussianRegularProcess t ω) =
      fun t => (Real.cosh t)⁻¹ * gaussianPowerSeries ω (Real.tanh t) := funext he
  apply hs u hZu
  rw [heq]
  simpa only [Function.comp_apply, hu, hzero, mul_zero, zero_mul, add_zero] using hmul

end KacLimitSet2611
