import KacFiniteMomentLimitSet.RandomCircleMoment
import KacFiniteMomentLimitSet.AnalyticCircleBound

set_option autoImplicit false

open MeasureTheory Complex Metric Set

namespace KacFiniteMomentLimitSet

theorem random_circle_average_norm_exponential_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (F : Ω → ℂ → ℂ) (c : ℂ) (R M : ℝ)
    (hJoint : AEStronglyMeasurable (fun p : ℝ × Ω => F p.2 (circleMap c R p.1)) (circleAngleMeasure.prod μ))
    (hCont : ∀ᵐ sample ∂μ, ContinuousOn (F sample) (sphere c |R|))
    (hMom : ∀ θ : ℝ, Integrable (fun sample => Real.exp (‖F sample (circleMap c R θ)‖ / 2)) μ ∧
      (∫ sample, Real.exp (‖F sample (circleMap c R θ)‖ / 2) ∂μ) ≤ M) :
    Integrable (fun sample => Real.exp (Real.circleAverage (fun z => ‖F sample z‖) c R / 2)) μ ∧
      (∫ sample, Real.exp (Real.circleAverage (fun z => ‖F sample z‖) c R / 2) ∂μ) ≤ M := by
  let E (sample : Ω) (z : ℂ) : ℂ := (Real.exp (‖F sample z‖ / 2) : ℂ)
  have hJointReal : AEMeasurable (fun p : ℝ × Ω => Real.exp (‖F p.2 (circleMap c R p.1)‖ / 2))
      (circleAngleMeasure.prod μ) := (hJoint.norm.aemeasurable.div_const 2).exp
  have hJointE : AEStronglyMeasurable (fun p : ℝ × Ω => E p.2 (circleMap c R p.1))
      (circleAngleMeasure.prod μ) := (Complex.measurable_ofReal.comp_aemeasurable hJointReal).aestronglyMeasurable
  have hContE : ∀ᵐ sample ∂μ, ContinuousOn (E sample) (sphere c |R|) := by
    filter_upwards [hCont] with sample hsample
    exact Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn (hsample.norm.div_const 2))
  have hMomE (θ : ℝ) : Integrable (fun sample => ‖E sample (circleMap c R θ)‖ ^ 1) μ ∧
      (∫ sample, ‖E sample (circleMap c R θ)‖ ^ 1 ∂μ) ≤ M := by
    simpa only [E, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), pow_one] using hMom θ
  have hAverage := random_circle_average_norm_power_bound E c R hJointE hContE 1 M hMomE
  have hAverage' : Integrable (fun sample => Real.circleAverage (fun z => Real.exp (‖F sample z‖ / 2)) c R) μ ∧
      (∫ sample, Real.circleAverage (fun z => Real.exp (‖F sample z‖ / 2)) c R ∂μ) ≤ M := by
    simpa only [E, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), pow_one] using hAverage
  have hMean : AEStronglyMeasurable (fun sample => Real.circleAverage (fun z => ‖F sample z‖) c R) μ := by
    simp only [circle_average_eq_angle_integral]
    exact hJoint.norm.prod_swap.integral_prod_right'
  have hMeas : AEStronglyMeasurable
      (fun sample => Real.exp (Real.circleAverage (fun z => ‖F sample z‖) c R / 2)) μ :=
    (hMean.aemeasurable.div_const 2).exp.aestronglyMeasurable
  have hPoint : ∀ᵐ sample ∂μ,
      Real.exp (Real.circleAverage (fun z => ‖F sample z‖) c R / 2) ≤
        Real.circleAverage (fun z => Real.exp (‖F sample z‖ / 2)) c R := by
    filter_upwards [hCont] with sample hsample
    have hJensen := circle_average_exp_jensen (hsample.norm.div_const 2)
    have hScale : Real.circleAverage (fun z => ‖F sample z‖ / 2) c R =
        Real.circleAverage (fun z => ‖F sample z‖) c R / 2 := by
      simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using Real.circleAverage_fun_smul
        (a := (2 : ℝ)⁻¹) (f := fun z => ‖F sample z‖) (c := c) (R := R)
    rwa [hScale] at hJensen
  have hInt : Integrable (fun sample => Real.exp (Real.circleAverage (fun z => ‖F sample z‖) c R / 2)) μ :=
    hAverage'.1.mono' hMeas (hPoint.mono (fun sample h => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact h))
  exact ⟨hInt, (integral_mono_ae hInt hAverage'.1 hPoint).trans hAverage'.2⟩

end KacFiniteMomentLimitSet
