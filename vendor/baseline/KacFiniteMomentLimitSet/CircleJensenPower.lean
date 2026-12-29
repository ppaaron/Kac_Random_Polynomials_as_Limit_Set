import KacFiniteMomentLimitSet.CircleAngleMeasure

set_option autoImplicit false

open MeasureTheory Complex Set Metric

namespace KacFiniteMomentLimitSet

theorem circle_average_power_jensen {h : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hCont : ContinuousOn h (sphere c |R|))
    (hNonneg : ∀ z ∈ sphere c |R|, 0 ≤ h z) (n : ℕ) :
    Real.circleAverage h c R ^ n ≤ Real.circleAverage (fun z => h z ^ n) c R := by
  have hInt := circle_angle_integrable_of_circleIntegrable hCont.circleIntegrable'
  have hIntPow := circle_angle_integrable_of_circleIntegrable (hCont.pow n).circleIntegrable'
  rw [circle_average_eq_angle_integral, circle_average_eq_angle_integral]
  exact (convexOn_pow n).map_integral_le (continuous_pow n).continuousOn isClosed_Ici
    (ae_of_all _ (fun θ => hNonneg _ (circleMap_mem_sphere' c R θ))) hInt hIntPow

end KacFiniteMomentLimitSet
