import KacSecondMomentLimitSet.ProfileBandParameters
import KacFiniteMomentLimitSet.InitialWindowScales

set_option autoImplicit false

open Filter KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

theorem profile_band_guard_div_length_zero {κ : ℝ} (hκ : κ < 1) :
    Tendsto (fun L : ℝ => profileBandGuard κ L/L) atTop (𝓝 0) := by
  have hPow : Tendsto (fun L : ℝ => L^κ/L) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_rpow_ratio_zero hκ
  have hOne : Tendsto (fun L : ℝ => (1 : ℝ)/L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h := (hPow.const_mul 2).add hOne
  convert h using 1 <;> dsimp only [profileBandGuard] <;> ring

theorem profile_band_step_width_upper {κ L : ℝ} (hL : 0 ≤ L) :
    ((1/2)*Real.log 2)*(profileBandStep κ L : ℝ) ≤ L+2*profileBandGuard κ L+(1/2)*Real.log 2 := by
  have hGuard := profile_band_guard_lower (κ := κ) hL
  have hCeil := Nat.ceil_lt_add_one
    (show 0 ≤ (L+2*profileBandGuard κ L)/((1/2)*Real.log 2) by positivity)
  have hMul := mul_le_mul_of_nonneg_left hCeil.le (show 0 ≤ (1/2)*Real.log 2 by positivity)
  dsimp only [profileBandStep]
  exact hMul.trans_eq (by field_simp)

theorem profile_band_covered_length_ratio_one {κ : ℝ} (hκ : κ < 1) :
    Tendsto (fun L : ℝ => ((1/2)*Real.log 2)*(profileBandStep κ L : ℝ)/L) atTop (𝓝 1) := by
  have hConst : Tendsto (fun L : ℝ => ((1/2)*Real.log 2)/L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hUpper : Tendsto (fun L : ℝ => (2*profileBandGuard κ L+(1/2)*Real.log 2)/L) atTop (𝓝 0) := by
    have h := ((profile_band_guard_div_length_zero hκ).const_mul 2).add hConst
    have hFun : (fun L : ℝ => (2*profileBandGuard κ L+(1/2)*Real.log 2)/L) =
        (fun L => 2*(profileBandGuard κ L/L)+((1/2)*Real.log 2)/L) := by funext L; ring
    rw [hFun]
    simpa only [mul_zero,add_zero] using h
  have hDiff : Tendsto (fun L : ℝ => ((1/2)*Real.log 2)*(profileBandStep κ L : ℝ)/L-1) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hUpper
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      have hWidth := profile_band_step_width κ L
      have hGuard := profile_band_guard_lower (κ := κ) hL.le
      have hRatio := (le_div_iff₀ hL).mpr (by linarith only [hWidth,hGuard] : (1 : ℝ)*L ≤
        ((1/2)*Real.log 2)*(profileBandStep κ L : ℝ))
      linarith only [hRatio]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      have hRatio := div_le_div_of_nonneg_right (profile_band_step_width_upper (κ := κ) hL.le) hL.le
      have hIdentity : (L+2*profileBandGuard κ L+(1/2)*Real.log 2)/L =
          1+(2*profileBandGuard κ L+(1/2)*Real.log 2)/L := by field_simp; ring
      rw [hIdentity] at hRatio
      linarith only [hRatio]
  convert hDiff.add_const 1 using 1 <;> ring

noncomputable def profileBandProbability (r L : ℝ) : ℝ := Real.exp (-2*r*L)/8

theorem profile_band_probability_pos (r L : ℝ) : 0 < profileBandProbability r L := by
  exact div_pos (Real.exp_pos _) (by norm_num)

theorem profile_band_probability_log_cost (r L : ℝ) :
    -Real.log (profileBandProbability r L) = Real.log 8+2*r*L := by
  rw [profileBandProbability,Real.log_div (Real.exp_ne_zero _) (by norm_num),Real.log_exp]
  ring

theorem eventually_profile_band_cost_lt_width {r : ℝ} (hr : r < 1) (κ : ℝ) :
    ∀ᶠ L : ℝ in atTop, -Real.log (profileBandProbability r L) <
      (profileBandStep κ L : ℝ)*Real.log 2 := by
  have hGrow : Tendsto (fun L : ℝ => (2*(1-r))*L) atTop atTop :=
    tendsto_id.const_mul_atTop (mul_pos (by norm_num) (sub_pos.mpr hr))
  filter_upwards [hGrow.eventually (eventually_gt_atTop (Real.log 8)),eventually_ge_atTop (0 : ℝ)] with L hGap hL
  rw [profile_band_probability_log_cost]
  have hWidth := profile_band_step_width κ L
  have hGuard := profile_band_guard_lower (κ := κ) hL
  nlinarith only [hGap,hWidth,hGuard]

end KacSecondMomentLimitSet
