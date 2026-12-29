import KacLimitSet2611.WienerHopfIntervalExhaustion
import KacLimitSet2611.WienerHopfWindowScaling
import KacLimitSet2611.WienerHopfSpectralMoments

/-! All positive-order normalized window moments converge to the actual
whole-line spectral moments. After dilation, endpoints form a null set and
interior points see intervals exhausting the line. -/

open MeasureTheory Set Filter
open scoped Topology

namespace KacLimitSet2611

theorem tendsto_integral_whIntervalKernel_centered (n : ℕ) :
    Tendsto (fun L : ℝ =>
      ∫ u in Icc (0:ℝ) 1, whIntervalKernel (-L*u) (L*(1-u)) n 0 0)
      atTop (𝓝 (whConvolutionDensity n 0)) := by
  letI := whWindowMeasure_finite 1
  letI : NoAtoms (whWindowMeasure 1) := by
    unfold whWindowMeasure
    infer_instance
  have hmeas : ∀ᶠ L : ℝ in atTop,
      AEStronglyMeasurable
        (fun u : ℝ => whIntervalKernel (-L*u) (L*(1-u)) n 0 0) (whWindowMeasure 1) :=
    Eventually.of_forall (fun L => (continuous_whIntervalKernel_centered L n).aestronglyMeasurable)
  have hbound : ∀ᶠ L : ℝ in atTop, ∀ᵐ u ∂whWindowMeasure 1,
      ‖whIntervalKernel (-L*u) (L*(1-u)) n 0 0‖ ≤ 1/Real.pi := by
    exact Eventually.of_forall (fun L => ae_of_all _ (fun u => by
      rw [Real.norm_eq_abs]
      exact whIntervalKernel_abs_le _ _ _ _ _))
  have hlim : ∀ᵐ u ∂whWindowMeasure 1,
      Tendsto (fun L : ℝ => whIntervalKernel (-L*u) (L*(1-u)) n 0 0)
        atTop (𝓝 (whConvolutionDensity n 0)) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc (0:ℝ) 1) measurableSet_Icc,
      (whWindowMeasure 1).ae_ne 0, (whWindowMeasure 1).ae_ne 1] with u hu h0 h1
    exact tendsto_whIntervalKernel_centered u
      ⟨lt_of_le_of_ne hu.1 (Ne.symm h0), lt_of_le_of_ne hu.2 h1⟩ n
  have hd := tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ => 1/Real.pi) hmeas hbound (integrable_const (1/Real.pi)) hlim
  simpa only [integral_const, smul_eq_mul,
    whWindowMeasure_real_univ 1 (by norm_num), one_mul] using hd

theorem tendsto_whWindowPowerMoment_normalized (n : ℕ) :
    Tendsto (fun L : ℝ => whWindowPowerMoment L n/L) atTop
      (𝓝 (whSpectralMoment n)) := by
  have ht := tendsto_integral_whIntervalKernel_centered n
  rw [whConvolutionDensity_zero_eq_spectralMoment] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  exact (whWindowPowerMoment_normalized_eq L hL n).symm

end KacLimitSet2611
