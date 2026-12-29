import KacSecondMomentLimitSet.EndpointDimensionBudget

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacSecondMomentLimitSet

theorem endpoint_spatial_cost_budget {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) {L : ℝ} (hL : 0 < L) :
    ∀ᶠ T : ℝ in atTop,
      (endpointSpatialDepth B T : ℝ) * L ≤ endpointDecayRate * (endpointRootThreshold B ε T : ℝ) := by
  have hJ := endpointSpatialCount_div_rpow_zero hB (by norm_num : (0 : ℝ) < 3 / 4)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hJ.eventually (eventually_le_nhds (div_pos endpointDecayRate_pos hL)),
    endpointRootThreshold_lower_rpow hB hε (by norm_num : (3 / 4 : ℝ) < 1)] with T hT hRatio hLower
  have hJBound := (div_le_iff₀ (Real.rpow_pos_of_pos hT (3 / 4 : ℝ))).mp hRatio
  have hJCost : (endpointSpatialCount B T : ℝ) * L ≤ endpointDecayRate * T ^ (3 / 4 : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hJBound hL.le
    convert hh using 1 <;> field_simp [hL.ne'] <;> ring
  have hDepth : (endpointSpatialDepth B T : ℝ) ≤ endpointSpatialCount B T := Nat.cast_le.mpr (Nat.le_succ _)
  exact ((mul_le_mul_of_nonneg_right hDepth hL.le).trans hJCost).trans
    (mul_le_mul_of_nonneg_left hLower endpointDecayRate_pos.le)

theorem endpoint_threshold_radius_budget {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, endpointDecayRate * (endpointRootThreshold B ε T : ℝ) ≤ T / 4 := by
  have hRate := endpointDecayRate_pos
  have hRatio := endpointRootThreshold_div_zero hB hε
  filter_upwards [eventually_gt_atTop (0 : ℝ), hRatio.eventually
    (eventually_le_nhds (by positivity : (0 : ℝ) < 1 / (4 * endpointDecayRate)))] with T hT hRatio
  have hh := (div_le_iff₀ hT).mp hRatio
  calc
    _ ≤ endpointDecayRate * ((1 / (4 * endpointDecayRate)) * T) :=
      mul_le_mul_of_nonneg_left hh endpointDecayRate_pos.le
    _ = _ := by field_simp [endpointDecayRate_pos.ne'] <;> ring

theorem endpoint_threshold_dimension_budget {B ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) (C : ℕ)
    (hC : 16 / (endpointDecayRate * ε) ≤ (C : ℝ)) :
    4 * T ≤ (endpointDecayRate / 2) * (endpointRootThreshold B ε T : ℝ) * (endpointAnchorDimension B C T : ℝ) := by
  have hConstant := (div_le_iff₀ (mul_pos endpointDecayRate_pos hε)).mp hC
  have hCoefficient : (4 : ℝ) ≤ (endpointDecayRate / 2) * (ε * (C : ℝ) / 2) := by nlinarith only [hConstant]
  have hProduct := endpoint_threshold_dimension_product (B := B) hε hT C
  calc
    _ ≤ ((endpointDecayRate / 2) * (ε * (C : ℝ) / 2)) * T := mul_le_mul_of_nonneg_right hCoefficient hT
    _ = (endpointDecayRate / 2) * ((ε * (C : ℝ) / 2) * T) := by ring
    _ ≤ (endpointDecayRate / 2) * ((endpointRootThreshold B ε T : ℝ) * (endpointAnchorDimension B C T : ℝ)) :=
      mul_le_mul_of_nonneg_left hProduct (half_pos endpointDecayRate_pos).le
    _ = _ := by ring

noncomputable def endpointDimensionMultiplier (ε : ℝ) : ℕ := ⌈16 / (endpointDecayRate * ε)⌉₊ + 2

theorem endpointDimensionMultiplier_lower (ε : ℝ) :
    16 / (endpointDecayRate * ε) ≤ (endpointDimensionMultiplier ε : ℝ) := by
  exact (Nat.le_ceil _).trans (by
    change (⌈16 / (endpointDecayRate * ε)⌉₊ : ℝ) ≤ ((⌈16 / (endpointDecayRate * ε)⌉₊ + 2 : ℕ) : ℝ)
    exact_mod_cast Nat.le_add_right ⌈16 / (endpointDecayRate * ε)⌉₊ 2)

end KacSecondMomentLimitSet
