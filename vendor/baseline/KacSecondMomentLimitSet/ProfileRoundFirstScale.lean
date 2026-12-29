import KacFiniteMomentLimitSet.InitialWindowScales
import Mathlib

set_option autoImplicit false

open Filter KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

noncomputable def profileRoundFirstIndex (T : ℝ) : ℕ := ⌈Real.sqrt T/((1/2)*Real.log 2)⌉₊

theorem profile_round_first_center_lower (T : ℝ) :
    Real.sqrt T ≤ ((1/2)*Real.log 2)*(profileRoundFirstIndex T : ℝ) := by
  have h := (div_le_iff₀ (by positivity : 0 < (1/2)*Real.log 2)).mp
    (Nat.le_ceil (Real.sqrt T/((1/2)*Real.log 2)))
  dsimp only [profileRoundFirstIndex]
  nlinarith only [h]

theorem profile_round_first_center_upper (T : ℝ) :
    ((1/2)*Real.log 2)*(profileRoundFirstIndex T : ℝ) ≤ Real.sqrt T+(1/2)*Real.log 2 := by
  have hCeil := Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.sqrt T/((1/2)*Real.log 2))
  have h := mul_le_mul_of_nonneg_left hCeil.le (show 0 ≤ (1/2)*Real.log 2 by positivity)
  dsimp only [profileRoundFirstIndex]
  exact h.trans_eq (by field_simp)

theorem profile_round_first_center_div_zero :
    Tendsto (fun T : ℝ => (((1/2)*Real.log 2)*(profileRoundFirstIndex T : ℝ))/T) atTop (𝓝 0) := by
  have hSqrt : Tendsto (fun T : ℝ => Real.sqrt T/T) atTop (𝓝 0) := by
    simpa only [Real.rpow_one,Real.sqrt_eq_rpow] using
      tendsto_rpow_ratio_zero (by norm_num : (1/2 : ℝ) < 1)
  have hConst : Tendsto (fun T : ℝ => ((1/2)*Real.log 2)/T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hUpper : Tendsto (fun T : ℝ => (Real.sqrt T+(1/2)*Real.log 2)/T) atTop (𝓝 0) := by
    have h := hSqrt.add hConst
    have hFun : (fun T : ℝ => (Real.sqrt T+(1/2)*Real.log 2)/T) =
      (fun T => Real.sqrt T/T+((1/2)*Real.log 2)/T) := by funext T; ring
    rw [hFun]
    simpa only [add_zero] using h
  apply squeeze_zero' _ _ hUpper
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact div_le_div_of_nonneg_right (profile_round_first_center_upper T) hT.le

theorem profile_round_first_index_tendsto : Tendsto profileRoundFirstIndex atTop atTop := by
  apply tendsto_atTop.2
  intro M
  have hQ : 0 < (1/2)*Real.log 2 := by positivity
  filter_upwards [Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop (((1/2)*Real.log 2)*(M : ℝ)))] with T hT
  have hMul : ((1/2)*Real.log 2)*(M : ℝ) ≤ ((1/2)*Real.log 2)*(profileRoundFirstIndex T : ℝ) :=
    hT.trans (profile_round_first_center_lower T)
  exact Nat.cast_le.mp ((mul_le_mul_iff_of_pos_left hQ).mp hMul)

end KacSecondMomentLimitSet
