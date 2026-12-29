import KacLimitSet2611.WienerHopfBoundaryPressure
import KacLimitSet2611.PressureUpper

/-! Upper pressure from an explicitly assumed squared generating-function
identity with the actual endpoint factor. The identity for concrete Gaussian
zero counts remains unproved; all boundary upper control is supplied here. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace KacLimitSet2611

theorem eventually_log_upper_of_boundary_identity (θ : ℝ) (M : ℝ → ℝ)
    (hM : ∀ᶠ L in atTop, 0 < M L)
    (hid : ∀ᶠ L in atTop, (M L)^2 =
      whFredholmKernelSeries L (Real.exp (2*θ)-1) *
        whBoundaryFactor L (Real.exp θ) (Real.exp_pos θ))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L in atTop, Real.log (M L)/L < kacPressure θ+ε := by
  have ht := (whLogDet_boundaryEnvelope_pressure_tilt θ).eventually
    (eventually_lt_nhds (show 2*kacPressure θ < 2*kacPressure θ+2*ε by linarith))
  filter_upwards [hM,hid,ht,eventually_gt_atTop (0:ℝ)] with L hML hi hupper hL
  have hi' : (M L)^2 = whFredholmKernelSeries L ((Real.exp θ)^2-1) *
      whBoundaryFactor L (Real.exp θ) (Real.exp_pos θ) := by
    simpa only [whBoundary_tilt_parameter] using hi
  have hb := log_square_identity_le_boundaryEnvelope L (Real.exp θ) (M L)
    hL.le (Real.exp_pos θ) hML hi'
  rw [whBoundary_tilt_parameter] at hb
  have hd := div_le_div_of_nonneg_right hb hL.le
  rw [mul_div_assoc] at hd
  linarith

theorem eventually_cgf_upper_of_boundary_identity
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℝ → Ω → ℝ) (θ : ℝ)
    (hint : ∀ᶠ L in atTop, Integrable (fun ω => Real.exp (θ*X L ω)) μ)
    (hid : ∀ᶠ L in atTop, (mgf (X L) μ θ)^2 =
      whFredholmKernelSeries L (Real.exp (2*θ)-1) *
        whBoundaryFactor L (Real.exp θ) (Real.exp_pos θ))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L in atTop, cgf (X L) μ θ/L < kacPressure θ+ε := by
  exact eventually_log_upper_of_boundary_identity θ (fun L => mgf (X L) μ θ)
    (hint.mono (fun _ hi => mgf_pos hi)) hid ε hε

theorem eventually_exp_tail_of_boundary_identity
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℝ → Ω → ℝ) (θ a ε : ℝ) (hθ : 0 ≤ θ) (hε : 0 < ε)
    (hint : ∀ᶠ L in atTop, Integrable (fun ω => Real.exp (θ*X L ω)) μ)
    (hid : ∀ᶠ L in atTop, (mgf (X L) μ θ)^2 =
      whFredholmKernelSeries L (Real.exp (2*θ)-1) *
        whBoundaryFactor L (Real.exp θ) (Real.exp_pos θ)) :
    ∀ᶠ L in atTop, μ.real {ω | a*L ≤ X L ω} ≤
      Real.exp (-(a*θ-kacPressure θ-ε)*L) := by
  filter_upwards [hint,eventually_cgf_upper_of_boundary_identity X θ hint hid ε hε,
    eventually_gt_atTop (0:ℝ)] with L hi hb hL
  have hc : cgf (X L) μ θ < (kacPressure θ+ε)*L := (div_lt_iff₀ hL).mp hb
  calc
    _ ≤ Real.exp (-θ*(a*L)+cgf (X L) μ θ) := measure_ge_le_exp_cgf _ hθ hi
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      nlinarith

end KacLimitSet2611
