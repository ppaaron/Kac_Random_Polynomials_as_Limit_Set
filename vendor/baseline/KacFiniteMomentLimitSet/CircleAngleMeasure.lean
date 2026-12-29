import Mathlib

set_option autoImplicit false

open MeasureTheory Complex Set

namespace KacFiniteMomentLimitSet

noncomputable def circleAngleMeasure : Measure ℝ :=
  ENNReal.ofReal ((2 * Real.pi)⁻¹) • (volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))

instance circleAngleMeasure_isProbabilityMeasure : IsProbabilityMeasure circleAngleMeasure := by
  constructor
  simp only [circleAngleMeasure, Measure.smul_apply, Measure.restrict_apply_univ,
    smul_eq_mul, Real.volume_Ioc, sub_zero]
  rw [← ENNReal.ofReal_mul (inv_pos.mpr Real.two_pi_pos).le,
    inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one]

theorem circle_average_eq_angle_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) (c : ℂ) (R : ℝ) :
    Real.circleAverage f c R = ∫ θ : ℝ, f (circleMap c R θ) ∂circleAngleMeasure := by
  rw [circleAngleMeasure, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr Real.two_pi_pos).le,
    Real.circleAverage, intervalIntegral.integral_of_le Real.two_pi_pos.le]

theorem circleAngleMeasure_ae_interval : ∀ᵐ θ ∂circleAngleMeasure, θ ∈ Ioc 0 (2 * Real.pi) := by
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _

theorem circle_angle_integrable_of_circleIntegrable {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} {c : ℂ} {R : ℝ} (hf : CircleIntegrable f c R) :
    Integrable (fun θ : ℝ => f (circleMap c R θ)) circleAngleMeasure := by
  have hI := (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hf
  exact hI.smul_measure ENNReal.ofReal_ne_top

end KacFiniteMomentLimitSet
