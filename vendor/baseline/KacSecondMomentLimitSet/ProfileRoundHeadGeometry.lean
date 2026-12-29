import KacSecondMomentLimitSet.ProfileRoundFirstScale
import KacSecondMomentLimitSet.CoreUnitWindow

set_option autoImplicit false

open Filter KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

theorem shifted_log_div_zero (c : ℝ) :
    Tendsto (fun T : ℝ => Real.log (T+c)/T) atTop (𝓝 0) := by
  have hRatio : Tendsto (fun T : ℝ => (T+c)/T) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun T : ℝ => c/T) atTop (𝓝 0))
    have hh : Tendsto (fun T : ℝ => 1+c/T) atTop (𝓝 1) := by simpa only [add_zero] using h.const_add 1
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    field_simp <;> ring
  have hLog : Tendsto (fun T : ℝ => Real.log (T+c)/(T+c)) atTop (𝓝 0) := by
    apply (show Tendsto (fun T : ℝ => Real.log T/T) atTop (𝓝 0) from ?_).comp (tendsto_atTop_add_const_right _ c tendsto_id)
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  have h := hLog.mul hRatio
  apply (show Tendsto _ atTop (𝓝 (0 : ℝ)) by simpa only [zero_mul] using h).congr'
  filter_upwards [eventually_gt_atTop (-c)] with T hT
  change (Real.log (T+c)/(T+c))*((T+c)/T) = Real.log (T+c)/T
  have hShift : T+c ≠ 0 := ne_of_gt (by linarith only [hT])
  field_simp [hShift]

theorem shifted_core_cell_count_div_half (c : ℝ) :
    Tendsto (fun T : ℝ => (secondMomentCoreCellCount (T+c) : ℝ)/T) atTop (𝓝 (1/2)) := by
  have hRatio : Tendsto (fun T : ℝ => (T+c)/T) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun T : ℝ => c/T) atTop (𝓝 0))
    have hh : Tendsto (fun T : ℝ => 1+c/T) atTop (𝓝 1) := by simpa only [add_zero] using h.const_add 1
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    field_simp <;> ring
  have h := (secondMomentCoreCellCount_div_tendsto.comp (tendsto_atTop_add_const_right _ c tendsto_id)).mul hRatio
  apply (show Tendsto _ atTop (𝓝 (1/2 : ℝ)) by simpa only [mul_one] using h).congr'
  filter_upwards [eventually_gt_atTop (-c)] with T hT
  dsimp only [Function.comp_apply,id_eq]
  have hShift : T+c ≠ 0 := ne_of_gt (by linarith only [hT])
  field_simp [hShift]

theorem profile_round_head_after_log (R c : ℝ) :
    ∀ᶠ T : ℝ in atTop,
      3*Real.log (T+c) ≤ ((1/2)*Real.log 2)*(profileRoundFirstIndex T : ℝ)+R := by
  have hLimit : Tendsto (fun T : ℝ => (3*(Real.log 2+Real.log T)-R)/Real.sqrt T) atTop (𝓝 0) := by
    have hLog := (tendsto_log_const_add_div_rpow (Real.log 2) (by norm_num : (0 : ℝ) < 1/2)).const_mul 3
    have hR : Tendsto (fun T : ℝ => R/T^(1/2 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2))
    simpa only [Real.sqrt_eq_rpow,sub_div,mul_div_assoc,mul_zero,sub_zero] using hLog.sub hR
  filter_upwards [hLimit.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop (max 0 (-c)),eventually_ge_atTop c] with T hSmall hT hTc
  have hTpos : 0 < T := (le_max_left _ _).trans_lt hT
  have hShift : 0 < T+c := by have hh := (le_max_right 0 (-c)).trans_lt hT; linarith only [hh]
  have hLog : Real.log (T+c) ≤ Real.log 2+Real.log T := by
    have h := Real.log_le_log hShift (by linarith only [hTc] : T+c ≤ 2*T)
    simpa only [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hTpos.ne'] using h
  have hBound := (div_le_iff₀ (Real.sqrt_pos.mpr hTpos)).mp hSmall
  have hFirst := profile_round_first_center_lower T
  linarith only [hBound,hLog,hFirst]

end KacSecondMomentLimitSet
