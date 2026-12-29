import KacSecondMomentLimitSet.EndpointParameterGeometry
import KacSecondMomentLimitSet.EndpointThresholdBudgets
import KacSecondMomentLimitSet.EndpointNumericBudgets

set_option autoImplicit false

open Filter MeasureTheory KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

noncomputable def endpointSummableBudget (b : ℕ) : ℝ :=
  1024 * Real.exp 1 ^ 2 * Real.exp (-(endpointDecayRate * (dyadicLogScale b) ^ (3 / 4 : ℝ))) +
    Real.exp (-(2 * dyadicLogScale b))

theorem endpoint_selected_parameter_budget {B ε r p : ℝ}
    (hB : 0 < B) (hε : 0 < ε) (hr : 0 < r) (hp : 0 < p) (C : ℕ)
    (hC : 16 / (endpointDecayRate * ε) ≤ (C : ℝ)) :
    ∀ᶠ b : ℕ in atTop,
      endpointBlockUpperBudget r p b (endpointSpatialDepth B (dyadicLogScale b))
        (endpointAnchorDimension B C (dyadicLogScale b))
        (endpointRootThreshold B ε (dyadicLogScale b)) ≤ endpointSummableBudget b := by
  filter_upwards [endpoint_dyadic_parameter_geometry hB.le C,
    dyadicLogScale_tendsto.eventually (endpoint_spatial_cost_budget hB.le hε (Real.log_pos (by norm_num : (1 : ℝ) < 2))),
    dyadicLogScale_tendsto.eventually (endpoint_threshold_radius_budget hB hε),
    dyadicLogScale_tendsto.eventually (endpoint_dimension_exponential_budget hB.le hε hr hp C),
    dyadicLogScale_tendsto.eventually (endpointRootThreshold_lower_rpow hB.le hε (by norm_num : (3 / 4 : ℝ) < 1)),
    dyadicLogScale_tendsto.eventually (eventually_ge_atTop (0 : ℝ))]
    with b hGeometry hPrefix hRadius hDimension hLower hT
  have hCount : 4 * ((endpointSpatialDepth B (dyadicLogScale b) : ℝ) + 1) * Real.exp (1 / 2) ≤ Real.exp (dyadicLogScale b) := by
    simpa only [endpointSpatialCount, Nat.cast_add, Nat.cast_one] using hGeometry.2.2.2
  have hNumeric := endpoint_block_upper_budget_of_numeric_bounds hr hp b
    (endpointSpatialDepth B (dyadicLogScale b)) (endpointAnchorDimension B C (dyadicLogScale b))
    (endpointRootThreshold B ε (dyadicLogScale b)) hGeometry.2.2.1 hPrefix hRadius hDimension
    (endpoint_threshold_dimension_budget hε hT C hC) hCount
  apply hNumeric.trans
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hLower endpointDecayRate_pos.le))

theorem second_moment_endpoint_summable_probability
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop,
      (iidCoefficientMeasure ν).real (endpointBlockRootEvent b
        (endpointSpatialDepth B (dyadicLogScale b)) (endpointRootThreshold B ε (dyadicLogScale b))) ≤ endpointSummableBudget b := by
  obtain ⟨r, p, hr, hp, _, hBlock⟩ := second_moment_endpoint_explicit_block_budget hM hMean hSecond
  let C := endpointDimensionMultiplier ε
  filter_upwards [endpoint_dyadic_parameter_geometry hB.le C,
    endpoint_selected_parameter_budget hB hε hr hp C (endpointDimensionMultiplier_lower ε)] with b hGeometry hBudget
  have hd : 2 ≤ endpointAnchorDimension B C (dyadicLogScale b) := by
    unfold endpointAnchorDimension
    omega
  exact (hBlock b _ _ _ hGeometry.1 hd hGeometry.2.1).trans hBudget

end KacSecondMomentLimitSet
