import KacLimitSet2611.GaussianPowerSeries

/-! The complex analytic extension of the actual Gaussian power series. -/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace KacLimitSet2611

theorem summable_nat_add_one_mul_geometric {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * r^n) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖r‖ < 1 by simpa [Real.norm_eq_abs, abs_of_nonneg hr] using hr1)
  simpa only [pow_one, add_mul, one_mul] using h.add (summable_geometric_of_lt_one hr hr1)

noncomputable def gaussianComplexPowerSeries (ω : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' n, (ω n : ℂ) * z^n

theorem gaussianComplexPowerSeries_ofReal (ω : ℕ → ℝ) (x : ℝ) :
    gaussianComplexPowerSeries ω (x : ℂ) = (gaussianPowerSeries ω x : ℂ) := by
  rw [gaussianComplexPowerSeries, gaussianPowerSeries, Complex.ofReal_tsum]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow]

theorem gaussianComplexPowerSeries_analytic_ae :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, AnalyticOnNhd ℂ (gaussianComplexPowerSeries ω)
      (Metric.ball 0 1) := by
  filter_upwards [gaussianCoefficient_allRadii_ae] with ω hω
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n => (ω n : ℂ))
  have hfun : gaussianComplexPowerSeries ω = p.sum := by
    funext z
    simpa only [p, gaussianComplexPowerSeries, smul_eq_mul] using
      (FormalMultilinearSeries.ofScalars_sum_eq (fun n => (ω n : ℂ)) z).symm
  have hrad : 1 ≤ p.radius := by
    apply ENNReal.le_of_forall_nnreal_lt
    intro r hr
    apply FormalMultilinearSeries.le_radius_of_summable
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
    simpa only [p, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real] using
      hω r r.coe_nonneg hr1
  rw [hfun]
  intro z hz
  apply (p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hrad)).analyticAt_of_mem
  have hef : z ∈ Metric.eball (0 : ℂ) (1 : ℝ≥0∞) := by
    change edist z 0 < 1
    rw [edist_dist, ENNReal.ofReal_lt_one]
    exact hz
  exact lt_of_lt_of_le hef hrad

theorem gaussianComplexPowerSeries_norm_le_of_coeff_bound (ω : ℕ → ℝ) {r T : ℝ} {z : ℂ}
    (hr : 0 ≤ r) (hr1 : r < 1) (hT : 0 ≤ T) (hz : ‖z‖ ≤ r)
    (hω : ∀ n : ℕ, |ω n| ≤ T * ((n : ℝ) + 1)) :
    ‖gaussianComplexPowerSeries ω z‖ ≤ T * (∑' n : ℕ, ((n : ℝ) + 1) * r^n) := by
  have hsum := (summable_nat_add_one_mul_geometric hr hr1).mul_left T
  have hle (n : ℕ) : ‖(ω n : ℂ) * z^n‖ ≤ T * (((n : ℝ) + 1) * r^n) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, ← mul_assoc]
    exact mul_le_mul (hω n) (pow_le_pow_left₀ (norm_nonneg z) hz n) (by positivity) (by positivity)
  have hnorm : Summable (fun n : ℕ => ‖(ω n : ℂ) * z^n‖) :=
    hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  calc
    _ ≤ ∑' n, ‖(ω n : ℂ) * z^n‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, T * (((n : ℝ) + 1) * r^n) := hnorm.tsum_le_tsum hle hsum
    _ = _ := tsum_mul_left

end KacLimitSet2611
