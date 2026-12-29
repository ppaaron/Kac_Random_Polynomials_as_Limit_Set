import KacLimitSet2611.GaussianSechL2

/-! Mean-square continuity of the constructed series and its value at the origin.
Continuity here is in L2; it is not a statement about common sample paths. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace

namespace KacLimitSet2611

theorem gaussianSechL2_distance_sq (u v : ℝ) :
    ‖gaussianSechL2 u - gaussianSechL2 v‖^2 = 2 - 2*(Real.cosh (u-v))⁻¹ := by
  rw [norm_sub_sq_real, gaussianSechL2_norm, gaussianSechL2_norm, gaussianSechL2_inner]
  ring

theorem continuous_gaussianSechL2 : Continuous gaussianSechL2 := by
  apply continuous_iff_continuousAt.mpr
  intro u
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hc : Continuous (fun v : ℝ => 2 - 2*(Real.cosh (v-u))⁻¹) :=
    continuous_const.sub (continuous_const.mul
      ((Real.continuous_cosh.comp (continuous_id.sub continuous_const)).inv₀
        (fun v => (Real.cosh_pos (v-u)).ne')))
  have hsq : Tendsto (fun v => ‖gaussianSechL2 v - gaussianSechL2 u‖^2) (𝓝 u) (𝓝 0) := by
    simpa only [gaussianSechL2_distance_sq, sub_self, Real.cosh_zero, inv_one, mul_one]
      using hc.continuousAt.tendsto (x := u)
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using h

theorem gaussianSechL2_zero : gaussianSechL2 0 = gaussianCoefficientL2 0 := by
  unfold gaussianSechL2 sechHilbertSeries
  rw [tsum_eq_single 0]
  · simp [sechFeature]
  · intro n hn
    simp [sechFeature, zero_pow hn]

theorem gaussianSechProcess_zero_ae :
    gaussianSechProcess 0 =ᵐ[gaussianCoefficientMeasure] gaussianCoefficient 0 := by
  change (gaussianSechL2 0 : (ℕ → ℝ) → ℝ) =ᵐ[gaussianCoefficientMeasure] _
  rw [gaussianSechL2_zero]
  exact gaussianCoefficientL2_ae 0

end KacLimitSet2611
