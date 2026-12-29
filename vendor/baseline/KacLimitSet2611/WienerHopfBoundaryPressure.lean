import KacLimitSet2611.WienerHopfBoundaryBounds
import KacLimitSet2611.LogPolynomialCorrection
import KacLimitSet2611.WienerHopfPressure

/-! The actual endpoint factor has a sublinear logarithmic upper envelope.
Multiplying the actual Fredholm series by this positive envelope leaves its
normalized pressure unchanged. Positivity or a lower bound for the endpoint
factor itself is not asserted here. -/

open MeasureTheory Filter
open scoped Topology

namespace KacLimitSet2611

theorem whBoundaryFactor_log_envelope_nonneg (L z : ℝ) (hz : 0 < z) :
    0 ≤ Real.log (1+|whBoundaryFactor L z hz|) :=
  Real.log_nonneg (by linarith [abs_nonneg (whBoundaryFactor L z hz)])

theorem whBoundaryFactor_log_envelope_le (L z : ℝ) (hL : 0 ≤ L) (hz : 0 < z) :
    Real.log (1+|whBoundaryFactor L z hz|) ≤
      Real.log (1+whBoundaryFactorConstant z)+2*Real.log (1+L) :=
  log_one_add_abs_le_quadratic_majorant _ _ _ hL (whBoundaryFactorConstant_pos z).le
    (whBoundaryFactor_abs_le L z hL hz)

theorem tendsto_whBoundaryFactor_log_envelope (z : ℝ) (hz : 0 < z) :
    Tendsto (fun L : ℝ => Real.log (1+|whBoundaryFactor L z hz|)/L) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (tendsto_logPolynomialCorrection (whBoundaryFactorConstant z) 2)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    exact div_nonneg (whBoundaryFactor_log_envelope_nonneg L z hz) hL.le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    exact div_le_div_of_nonneg_right (whBoundaryFactor_log_envelope_le L z hL.le hz) hL.le

theorem whLogDet_boundaryEnvelope_pressure (z : ℝ) (hz : 0 < z) :
    Tendsto (fun L : ℝ => Real.log (whFredholmKernelSeries L (z^2-1) *
      (1+|whBoundaryFactor L z hz|))/L) atTop (𝓝 (whSymbolLogIntegral (z^2-1))) := by
  have ht := (whLogDet_pressure (z^2-1) (whBoundaryParameter_admissible z hz)).add
    (tendsto_whBoundaryFactor_log_envelope z hz)
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  rw [Real.log_mul (whFredholmKernelSeries_pos L _ hL.le
    (whBoundaryParameter_admissible z hz)).ne' (by positivity), add_div]

theorem whBoundary_tilt_parameter (θ : ℝ) :
    (Real.exp θ)^2-1 = Real.exp (2*θ)-1 := by
  rw [pow_two, ← Real.exp_add]
  congr 2
  ring

theorem whLogDet_boundaryEnvelope_pressure_tilt (θ : ℝ) :
    Tendsto (fun L : ℝ => Real.log (whFredholmKernelSeries L (Real.exp (2*θ)-1) *
      (1+|whBoundaryFactor L (Real.exp θ) (Real.exp_pos θ)|))/L)
      atTop (𝓝 (2*kacPressure θ)) := by
  have ht := whLogDet_boundaryEnvelope_pressure (Real.exp θ) (Real.exp_pos θ)
  simpa only [whBoundary_tilt_parameter,whSymbolLogIntegral_tilt] using ht

theorem log_square_identity_le_boundaryEnvelope (L z M : ℝ)
    (hL : 0 ≤ L) (hz : 0 < z) (hM : 0 < M)
    (hid : M^2 = whFredholmKernelSeries L (z^2-1)*whBoundaryFactor L z hz) :
    2*Real.log M ≤ Real.log (whFredholmKernelSeries L (z^2-1) *
      (1+|whBoundaryFactor L z hz|)) := by
  have hF := whFredholmKernelSeries_pos L _ hL (whBoundaryParameter_admissible z hz)
  have hb : M^2 ≤ whFredholmKernelSeries L (z^2-1)*(1+|whBoundaryFactor L z hz|) := by
    rw [hid]
    exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (whBoundaryFactor L z hz)]) hF.le
  have hh := Real.log_le_log (sq_pos_of_pos hM) hb
  simpa only [Real.log_pow, Nat.cast_ofNat] using hh

end KacLimitSet2611
