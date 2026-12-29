import KacLimitSet2611.PressureDerivative

/-! Exact normalization of the spectral symbol and the pressure slope at zero. -/

open MeasureTheory Filter
open scoped Topology

namespace KacLimitSet2611

theorem hasDerivAt_sech_primitive (t : ℝ) :
    HasDerivAt (fun x => (4/Real.pi)*Real.arctan (Real.exp ((Real.pi/2)*x)))
      (kacSpectralWeight t) t := by
  have hd := ((((hasDerivAt_id t).const_mul (Real.pi/2)).exp).arctan).const_mul
    (4/Real.pi)
  convert hd using 1
  simp only [kacSpectralWeight, Real.cosh_eq, Real.exp_neg, mul_one, id_eq]
  have he := (Real.exp_pos (Real.pi*t/2)).ne'
  have hpi := Real.pi_ne_zero
  have hsq : 1 + Real.exp (Real.pi*t/2)^2 ≠ 0 := by positivity
  have hsum : Real.exp (Real.pi*t/2) + (Real.exp (Real.pi*t/2))⁻¹ ≠ 0 := by positivity
  simp only [div_mul_eq_mul_div]
  field_simp
  <;> ring

theorem integral_kacSpectralWeight : (∫ t : ℝ, kacSpectralWeight t) = 2 := by
  have hc : 0 < Real.pi/2 := by positivity
  have hbot : Tendsto (fun x : ℝ => (4/Real.pi)*Real.arctan (Real.exp ((Real.pi/2)*x)))
      atBot (𝓝 0) := by
    have he := Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hc).mpr tendsto_id)
    simpa using ((Real.continuous_arctan.tendsto 0).comp he).const_mul (4/Real.pi)
  have htop : Tendsto (fun x : ℝ => (4/Real.pi)*Real.arctan (Real.exp ((Real.pi/2)*x)))
      atTop (𝓝 2) := by
    have he := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)
    have ht := (Real.tendsto_arctan_atTop.mono_right inf_le_left).comp he
    convert ht.const_mul (4/Real.pi) using 1
    field_simp
    <;> ring
  simpa using integral_of_hasDerivAt_of_tendsto hasDerivAt_sech_primitive
    integrable_kacSpectralWeight hbot htop

theorem deriv_kacPressure_zero_eq : deriv kacPressure 0 = 1/Real.pi := by
  rw [deriv_kacPressure_zero, integral_kacSpectralWeight]
  ring

theorem kacPressure_le_exp {θ : ℝ} (hθ : 0 ≤ θ) :
    kacPressure θ ≤ (Real.exp (2*θ)-1)/(2*Real.pi) := by
  have hi := integral_mono (integrable_kacPressureIntegrand hθ)
    (integrable_kacSpectralWeight.const_mul (Real.exp (2*θ)-1))
    (kacPressureIntegrand_le hθ)
  rw [integral_const_mul, integral_kacSpectralWeight] at hi
  have hh := mul_le_mul_of_nonneg_left hi (show 0 ≤ 1/(4*Real.pi) by positivity)
  convert hh using 1
  ring

end KacLimitSet2611
