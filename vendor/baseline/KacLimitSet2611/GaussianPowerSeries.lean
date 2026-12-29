import KacLimitSet2611.GaussianSeriesPointwise

/-! A common probability-one event on which the original Gaussian power series
is absolutely convergent and real analytic throughout the open unit interval. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace KacLimitSet2611

noncomputable def gaussianRadiusWindow (m : ℕ) : ℝ := 1 - (1/2 : ℝ)^m

theorem gaussianRadiusWindow_nonneg (m : ℕ) : 0 ≤ gaussianRadiusWindow m :=
  sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))

theorem gaussianRadiusWindow_lt_one (m : ℕ) : gaussianRadiusWindow m < 1 := by
  have h : 0 < (1/2 : ℝ)^m := pow_pos (by norm_num) m
  dsimp [gaussianRadiusWindow]
  linarith

theorem tendsto_gaussianRadiusWindow : Tendsto gaussianRadiusWindow atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1))
  simpa only [sub_zero] using h

theorem gaussianCoefficient_weightedNorm_ae (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, Summable (fun n => ‖ω n‖ * r^n) := by
  have hsum : Summable (fun n => ∫ ω, ‖r^n * gaussianCoefficient n ω‖
      ∂gaussianCoefficientMeasure) := by
    simp only [norm_mul, integral_const_mul]
    simp_rw [gaussianCoefficient_integral_norm]
    have h := (summable_geometric_of_lt_one hr hr1).mul_right
      (∫ x : ℝ, ‖x‖ ∂gaussianReal 0 1)
    simpa only [norm_pow, Real.norm_eq_abs, abs_of_nonneg hr] using h
  have h := ae_summable_norm_of_integral_norm _
    (fun n => (gaussianCoefficient_gaussian n).integrable.const_mul (r^n)) hsum
  filter_upwards [h] with ω hω
  simpa only [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg hr,
    gaussianCoefficient, mul_comm] using hω

theorem gaussianCoefficient_allRadii_ae :
    ∀ᵐ ω ∂gaussianCoefficientMeasure,
      ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => ‖ω n‖ * r^n) := by
  have h := ae_all_iff.mpr (fun m => gaussianCoefficient_weightedNorm_ae (gaussianRadiusWindow m)
    (gaussianRadiusWindow_nonneg m) (gaussianRadiusWindow_lt_one m))
  filter_upwards [h] with ω hω
  intro r hr hr1
  obtain ⟨m,hm⟩ := ((tendsto_order.mp tendsto_gaussianRadiusWindow).1 r hr1).exists
  exact (hω m).of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr n))
    (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hm.le n) (norm_nonneg _))

noncomputable def gaussianPowerSeries (ω : ℕ → ℝ) (x : ℝ) : ℝ := ∑' n, ω n * x^n

theorem gaussianPowerSeries_absolute_ae :
    ∀ᵐ ω ∂gaussianCoefficientMeasure,
      ∀ x : ℝ, |x| < 1 → Summable (fun n => ‖ω n * x^n‖) := by
  filter_upwards [gaussianCoefficient_allRadii_ae] with ω hω
  intro x hx
  simpa only [norm_mul, norm_pow, Real.norm_eq_abs] using hω |x| (abs_nonneg x) hx

theorem gaussianPowerSeries_eq_formal (ω : ℕ → ℝ) :
    gaussianPowerSeries ω = (FormalMultilinearSeries.ofScalars ℝ ω).sum := by
  funext x
  simpa only [gaussianPowerSeries, smul_eq_mul] using
    (FormalMultilinearSeries.ofScalars_sum_eq ω x).symm

theorem gaussianPowerSeries_radius_ae :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, 1 ≤ (FormalMultilinearSeries.ofScalars ℝ ω).radius := by
  filter_upwards [gaussianCoefficient_allRadii_ae] with ω hω
  apply ENNReal.le_of_forall_nnreal_lt
  intro r hr
  apply FormalMultilinearSeries.le_radius_of_summable
  have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
  simpa only [FormalMultilinearSeries.ofScalars_norm] using hω r r.coe_nonneg hr1

theorem gaussianPowerSeries_analytic_ae :
    ∀ᵐ ω ∂gaussianCoefficientMeasure,
      AnalyticOnNhd ℝ (gaussianPowerSeries ω) {x : ℝ | |x| < 1} := by
  filter_upwards [gaussianPowerSeries_radius_ae] with ω hω
  rw [gaussianPowerSeries_eq_formal]
  intro x hx
  apply ((FormalMultilinearSeries.ofScalars ℝ ω).hasFPowerSeriesOnBall
    (lt_of_lt_of_le zero_lt_one hω)).analyticAt_of_mem
  have hx1 : x ∈ Metric.eball (0 : ℝ) (1 : ℝ≥0∞) := by
    change edist x 0 < 1
    rw [edist_dist, dist_zero_right, Real.norm_eq_abs, ENNReal.ofReal_lt_one]
    exact hx
  exact lt_of_lt_of_le hx1 hω

end KacLimitSet2611
