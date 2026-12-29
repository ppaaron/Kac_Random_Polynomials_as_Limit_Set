import KacSecondMomentLimitSet.ProfileRoundBandCount
import KacSecondMomentLimitSet.ProfileRoundHeadGeometry
import KacSecondMomentLimitSet.ProfileBandAsymptotics

set_option autoImplicit false

open Filter KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

noncomputable def profileRoundCoreStart (R T : ℝ) : ℝ :=
  ((1/2)*Real.log 2)*(profileRoundFirstIndex T : ℝ)+R

noncomputable def profileRoundGapBudget (S : ℕ) (R L T : ℝ) : ℝ :=
  profileRoundCoreStart R T-3*Real.log (T+Real.log 2)+4+
    (profileRoundBandCount S T : ℝ)*(((1/2)*Real.log 2)*(S : ℝ)-L+2)+
    max 0 (3*Real.log (T+Real.log 2)+(secondMomentCoreCellCount (T+Real.log 2) : ℝ)-
      profileRoundCoreStart R T-(((1/2)*Real.log 2)*(S : ℝ))*(profileRoundBandCount S T : ℝ))

theorem profile_round_core_start_div_zero (R : ℝ) :
    Tendsto (fun T : ℝ => profileRoundCoreStart R T/T) atTop (𝓝 0) := by
  have hR : Tendsto (fun T : ℝ => R/T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  simpa only [profileRoundCoreStart,add_div,add_zero] using profile_round_first_center_div_zero.add hR

theorem profile_round_band_count_div_limit {S : ℕ} (hS : 1 ≤ S) :
    Tendsto (fun T : ℝ => (profileRoundBandCount S T : ℝ)/T) atTop
      (𝓝 ((1/2)/(((1/2)*Real.log 2)*(S : ℝ)))) := by
  have hw : ((1/2)*Real.log 2)*(S : ℝ) ≠ 0 := by positivity
  have h := (profile_round_band_width_div_half hS).div_const (((1/2)*Real.log 2)*(S : ℝ))
  apply h.congr
  intro T
  field_simp

set_option maxHeartbeats 3000000 in
theorem profile_round_gap_budget_div_limit {S : ℕ} (hS : 1 ≤ S) (R L : ℝ) :
    Tendsto (fun T : ℝ => profileRoundGapBudget S R L T/T) atTop
      (𝓝 ((((1/2)*Real.log 2)*(S : ℝ)-L+2)/(2*(((1/2)*Real.log 2)*(S : ℝ))))) := by
  let w : ℝ := ((1/2)*Real.log 2)*(S : ℝ)
  have hw : w ≠ 0 := by dsimp only [w]; positivity
  have hA := profile_round_core_start_div_zero R
  have ha : Tendsto (fun T : ℝ => (3*Real.log (T+Real.log 2))/T) atTop (𝓝 0) := by
    simpa only [mul_div_assoc,mul_zero] using (shifted_log_div_zero (Real.log 2)).const_mul 3
  have hN := shifted_core_cell_count_div_half (Real.log 2)
  have hB := profile_round_band_count_div_limit hS
  have hWB := profile_round_band_width_div_half hS
  let tail (T : ℝ) := 3*Real.log (T+Real.log 2)+(secondMomentCoreCellCount (T+Real.log 2) : ℝ)-
    profileRoundCoreStart R T-w*(profileRoundBandCount S T : ℝ)
  have hTail : Tendsto (fun T : ℝ => tail T/T) atTop (𝓝 0) := by
    simpa only [tail,add_div,sub_div,zero_add,sub_zero,sub_self] using ((ha.add hN).sub hA).sub hWB
  have hMax : Tendsto (fun T : ℝ => max 0 (tail T)/T) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0)).max hTail
    apply (show Tendsto _ atTop (𝓝 (0 : ℝ)) by simpa only [max_self] using h).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    by_cases hTailT : 0 ≤ tail T
    · rw [max_eq_right hTailT,max_eq_right (div_nonneg hTailT hT.le)]
    · have hTailT' := le_of_not_ge hTailT
      rw [max_eq_left hTailT',max_eq_left (div_nonpos_of_nonpos_of_nonneg hTailT' hT.le),zero_div]
  have hFour : Tendsto (fun T : ℝ => (4 : ℝ)/T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h := (((hA.sub ha).add hFour).add (hB.const_mul (w-L+2))).add hMax
  convert h using 1
  · funext T
    dsimp only [profileRoundGapBudget,tail,w]
    ring
  · dsimp only [w]
    field_simp
    ring

theorem profile_band_gap_fraction_zero {κ : ℝ} (hκ : κ < 1) :
    Tendsto (fun L : ℝ =>
      ((((1/2)*Real.log 2)*(profileBandStep κ L : ℝ)-L+2)/(2*(((1/2)*Real.log 2)*(profileBandStep κ L : ℝ)))))
      atTop (𝓝 0) := by
  have hW := profile_band_covered_length_ratio_one hκ
  have hTwo : Tendsto (fun L : ℝ => (2 : ℝ)/L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hNum := (hW.sub_const 1).add hTwo
  have h := hNum.div (hW.const_mul 2) (by norm_num : (2 : ℝ)*1 ≠ 0)
  apply (show Tendsto _ atTop (𝓝 (0 : ℝ)) by norm_num at h ⊢; exact h).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  change ((((1/2)*Real.log 2)*(profileBandStep κ L : ℝ)/L-1+2/L)/
    (2*(((1/2)*Real.log 2)*(profileBandStep κ L : ℝ)/L))) = _
  have hS := profile_band_step_pos (κ := κ) hL.le
  have hWidth : ((1/2)*Real.log 2)*(profileBandStep κ L : ℝ) ≠ 0 := by positivity
  field_simp [hL.ne',hWidth] <;> ring

end KacSecondMomentLimitSet
