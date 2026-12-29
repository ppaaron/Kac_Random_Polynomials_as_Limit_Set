import KacLimitSet2611.PressureNormalization
import KacLimitSet2611.SechRegressionKernel
import KacLimitSet2611.GaussianSignDifference

/-! The scalar kernel in the ordered sign recurrence, in arctangent form. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace KacLimitSet2611

noncomputable def gaussianOrderedSignKernel (x y : ℝ) : ℝ :=
  (4/Real.pi)*Real.arctan (Real.exp (x-y))

theorem hasDerivAt_gaussianOrderedSignKernel (x y : ℝ) :
    HasDerivAt (fun t => gaussianOrderedSignKernel t y)
      ((2/Real.pi)*sechCovariance y x) x := by
  have hlin : HasDerivAt (fun t : ℝ => (2/Real.pi)*(t-y)) (2/Real.pi) x := by
    simpa only [mul_one] using (((hasDerivAt_id x).sub_const y).const_mul (2/Real.pi))
  have h := (hasDerivAt_sech_primitive ((2/Real.pi)*(x-y))).comp x hlin
  have hscale (t : ℝ) : (Real.pi/2)*((2/Real.pi)*(t-y)) = t-y := by
    field_simp [Real.pi_ne_zero]
  have hscale' : Real.pi * ((2/Real.pi)*(x-y))/2 = x-y := by
    calc
      _ = (Real.pi/2)*((2/Real.pi)*(x-y)) := by ring
      _ = _ := hscale x
  convert h using 1
  · funext t
    simp only [gaussianOrderedSignKernel, Function.comp_apply, hscale]
  · rw [kacSpectralWeight, hscale', sechCovariance_comm y x]
    unfold sechCovariance
    ring

theorem tendsto_gaussianOrderedSignKernel_atBot (y : ℝ) :
    Tendsto (fun x => gaussianOrderedSignKernel x y) atBot (𝓝 0) := by
  have hs : Tendsto (fun x => x-y) atBot atBot :=
    tendsto_atBot.mpr (fun bound => (eventually_le_atBot (bound+y)).mono (fun x hx => by linarith))
  have he := Real.tendsto_exp_atBot.comp hs
  simpa only [gaussianOrderedSignKernel, Real.arctan_zero, mul_zero] using
    ((Real.continuous_arctan.tendsto 0).comp he).const_mul (4/Real.pi)

theorem integral_standardGaussian_realSign :
    (∫ x : ℝ, Real.sign x ∂gaussianReal 0 1) = 0 := by
  have hm : Measurable (fun x : ℝ => -x) := measurable_id.neg
  have h := integral_map (μ := gaussianReal 0 1) hm.aemeasurable measurable_realSign.aestronglyMeasurable
  simp only [gaussianReal_map_neg, neg_zero, Real.sign_neg, integral_neg] at h
  linarith

end KacLimitSet2611
