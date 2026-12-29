import KacFiniteMomentLimitSet.CenteredAnalyticCircleEnvelope

set_option autoImplicit false

open MeasureTheory Complex Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem centeredCoefficientCircleEnvelope_measurable
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (c : ι → ℂ → ℂ) (hc : ∀ i, Measurable (c i)) (z₀ : ℂ) (R : ℝ) :
    Measurable (centeredCoefficientCircleEnvelope X c z₀ R) := by
  have hJoint : Measurable (fun p : Ω × ℝ => ‖∑ i, (X i p.1 : ℂ) * c i (circleMap z₀ R p.2)‖) := by
    fun_prop
  have hMean := (hJoint.stronglyMeasurable.integral_prod_right' (ν := circleAngleMeasure)).measurable
  change Measurable (fun ω => 2 * Real.circleAverage (fun z => ‖∑ i, (X i ω : ℂ) * c i z‖) z₀ R)
  simpa only [circle_average_eq_angle_integral] using hMean.const_mul 2

end KacFiniteMomentLimitSet
