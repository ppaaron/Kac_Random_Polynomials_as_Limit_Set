import KacLimitSet2611.WienerHopfWindowMoments
import KacLimitSet2611.WienerHopfPressureReduction

/-! Unconditional deterministic large-window pressure for the actual kernel
Fredholm series. This does not identify it with any random zero-count
generating function and does not assert a bounded boundary remainder. -/

open Filter MeasureTheory
open scoped Topology

namespace KacLimitSet2611

theorem whLogDet_pressure (q : ℝ) (hq : -1 < q) :
    Tendsto (fun L : ℝ => Real.log (whFredholmKernelSeries L q)/L) atTop
      (𝓝 (whSymbolLogIntegral q)) :=
  whLogDet_pressure_of_moment_limits q hq tendsto_whWindowPowerMoment_normalized

theorem whLogDet_pressure_tilt (θ : ℝ) :
    Tendsto (fun L : ℝ => Real.log (whFredholmKernelSeries L (Real.exp (2*θ)-1))/L)
      atTop (𝓝 (2*kacPressure θ)) :=
  whLogDet_pressure_tilt_of_moment_limits θ tendsto_whWindowPowerMoment_normalized

theorem whLogDet_pressure_integral (q : ℝ) (hq : -1 < q) :
    Tendsto (fun L : ℝ => Real.log (whFredholmKernelSeries L q)/L) atTop
      (𝓝 ((1/(2*Real.pi)) * ∫ t : ℝ, Real.log (1+q*kacSpectralWeight t))) :=
  whLogDet_pressure q hq

theorem whLogDet_pressure_remainder (q : ℝ) (hq : -1 < q) :
    Tendsto (fun L : ℝ =>
      (Real.log (whFredholmKernelSeries L q)-L*whSymbolLogIntegral q)/L)
      atTop (𝓝 0) := by
  have he : (fun L : ℝ =>
      (Real.log (whFredholmKernelSeries L q)-L*whSymbolLogIntegral q)/L) =ᶠ[atTop]
      fun L => Real.log (whFredholmKernelSeries L q)/L-whSymbolLogIntegral q := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    rw [sub_div]
    congr 1
    field_simp
  have ht := (whLogDet_pressure q hq).sub_const (whSymbolLogIntegral q)
  rw [sub_self] at ht
  exact (tendsto_congr' he).mpr ht

end KacLimitSet2611
