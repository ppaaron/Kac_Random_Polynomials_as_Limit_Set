import KacSecondMomentLimitSet.EndpointRootParameters
import KacSecondMomentLimitSet.EndpointExplicitBlockBudget

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacSecondMomentLimitSet

theorem endpointRootThreshold_cast_tendsto {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    Tendsto (fun T : ℝ => (endpointRootThreshold B ε T : ℝ)) atTop atTop := by
  exact tendsto_atTop_mono' atTop (endpointRootThreshold_lower_rpow hB hε (by norm_num : (3 / 4 : ℝ) < 1))
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4))

theorem endpoint_dimension_power_div_threshold_zero {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (C k : ℕ) (hk : 0 < k) :
    Tendsto (fun T : ℝ => (endpointAnchorDimension B C T : ℝ) ^ k / (endpointRootThreshold B ε T : ℝ))
      atTop (𝓝 0) := by
  have hkReal : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  let α := (3 / 4 : ℝ) / (k : ℝ)
  have hα : 0 < α := div_pos (by norm_num) hkReal
  have hRatio := (endpointAnchorDimension_div_rpow_zero hB hα C).pow k
  have hNumerator : Tendsto (fun T : ℝ => (endpointAnchorDimension B C T : ℝ) ^ k / T ^ (3 / 4 : ℝ)) atTop (𝓝 0) := by
    have hPow : Tendsto (fun T : ℝ => ((endpointAnchorDimension B C T : ℝ) / T ^ α) ^ k) atTop (𝓝 0) := by
      simpa only [zero_pow hk.ne'] using hRatio
    apply hPow.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hDen : (T ^ α) ^ k = T ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]
      congr 1
      dsimp only [α]
      exact div_mul_cancel₀ _ hkReal.ne'
    rw [div_pow, hDen]
  apply squeeze_zero' _ _ hNumerator
  · exact Eventually.of_forall (fun T => div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
  · filter_upwards [endpointRootThreshold_lower_rpow hB hε (by norm_num : (3 / 4 : ℝ) < 1),
      eventually_gt_atTop (0 : ℝ)] with T hLower hT
    exact div_le_div_of_nonneg_left (pow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_pos_of_pos hT _) hLower

set_option maxHeartbeats 4000000 in
theorem endpoint_dimension_exponential_budget {B ε r p : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (hr : 0 < r) (hp : 0 < p) (C : ℕ) :
    ∀ᶠ T : ℝ in atTop,
      2 * endpointDimensionFactor r p (endpointAnchorDimension B C T) ≤
        Real.exp ((endpointDecayRate / 2) * (endpointRootThreshold B ε T : ℝ)) := by
  let A := 40 / (1 - Real.exp (-(1 / 4 : ℝ))) * max 1 r⁻¹ / Real.sqrt p
  have hGap : 0 < 1 - Real.exp (-(1 / 4 : ℝ)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hA : 0 < A := by dsimp only [A]; positivity
  have hConst : Tendsto (fun T : ℝ => (2 * A) / (endpointRootThreshold B ε T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (endpointRootThreshold_cast_tendsto hB hε)
  have hOne := endpoint_dimension_power_div_threshold_zero hB hε C 1 (by norm_num)
  have hThree := endpoint_dimension_power_div_threshold_zero hB hε C 3 (by norm_num)
  have hExponent : Tendsto (fun T : ℝ =>
      (2 * A + (endpointAnchorDimension B C T : ℝ) + 205 * (endpointAnchorDimension B C T : ℝ) ^ 3) /
        (endpointRootThreshold B ε T : ℝ)) atTop (𝓝 0) := by
    convert (hConst.add hOne).add (hThree.const_mul 205) using 1
    · funext T
      rw [pow_one]
      ring
    · norm_num
  filter_upwards [hExponent.eventually (eventually_le_nhds (half_pos endpointDecayRate_pos)),
    (endpointRootThreshold_cast_tendsto hB hε).eventually (eventually_ge_atTop (1 : ℝ))]
    with T hExponent hThreshold
  have hThresholdPos : 0 < (endpointRootThreshold B ε T : ℝ) := zero_lt_one.trans_le hThreshold
  have hExponentBound := (div_le_iff₀ hThresholdPos).mp hExponent
  let d := endpointAnchorDimension B C T
  have hTwoA : 2 * A ≤ Real.exp (2 * A) := by
    have hh := Real.add_one_le_exp (2 * A)
    linarith only [hh]
  have hD : (d : ℝ) ≤ Real.exp (d : ℝ) := by
    have hh := Real.add_one_le_exp (d : ℝ)
    linarith only [hh]
  calc
    _ = (2 * A) * (d : ℝ) * Real.exp (205 * (d : ℝ) ^ 3) := by unfold endpointDimensionFactor; dsimp only [A, d]; ring
    _ ≤ Real.exp (2 * A) * Real.exp (d : ℝ) * Real.exp (205 * (d : ℝ) ^ 3) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hTwoA hD (Nat.cast_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp (2 * A + (d : ℝ) + 205 * (d : ℝ) ^ 3) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr hExponentBound

end KacSecondMomentLimitSet
