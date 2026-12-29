import KacSecondMomentLimitSet.ProfileRoundGapBudget

set_option autoImplicit false

open Filter KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

theorem profile_density_coverage_limit {κ : ℝ} (hκ : κ < 1) (c : ℝ) :
    Tendsto (fun L : ℝ => c*L/(((1/2)*Real.log 2)*(profileBandStep κ L : ℝ))) atTop (𝓝 c) := by
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ => c) atTop (𝓝 c)).div
    (profile_band_covered_length_ratio_one hκ) (by norm_num : (1 : ℝ) ≠ 0)
  change Tendsto (fun L : ℝ => c/((((1/2)*Real.log 2)*(profileBandStep κ L : ℝ))/L)) atTop (𝓝 (c/1)) at h
  simpa only [div_one,div_div_eq_mul_div] using h

noncomputable def profileTargetHighCount (S : ℕ) (a c L T : ℝ) : ℕ :=
  min (profileRoundBandCount S T) ⌊a*T/(2*c*L)⌋₊

theorem profile_target_high_count_le (S : ℕ) (a c L T : ℝ) :
    profileTargetHighCount S a c L T ≤ profileRoundBandCount S T := min_le_left _ _

set_option maxHeartbeats 3000000 in
theorem profile_target_count_div_limit {S : ℕ} (hS : 1 ≤ S) {a c L : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hL : 0 < L)
    (hCoverage : a < c*L/(((1/2)*Real.log 2)*(S : ℝ))) :
    Tendsto (fun T : ℝ => 2*c*L*(profileTargetHighCount S a c L T : ℝ)/T) atTop (𝓝 a) := by
  let d : ℝ := 2*c*L
  have hd : 0 < d := by dsimp only [d]; positivity
  have hFull : Tendsto (fun T : ℝ => d*(profileRoundBandCount S T : ℝ)/T) atTop
      (𝓝 (c*L/(((1/2)*Real.log 2)*(S : ℝ)))) := by
    have h := (profile_round_band_count_div_limit hS).const_mul d
    convert h using 1
    · funext T; ring
    · dsimp only [d]; ring
  have hFloor : Tendsto (fun T : ℝ => d*(⌊a*T/d⌋₊ : ℝ)/T) atTop (𝓝 a) := by
    have hConst : Tendsto (fun T : ℝ => d/T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have hError : Tendsto (fun T : ℝ => a-d*(⌊a*T/d⌋₊ : ℝ)/T) atTop (𝓝 0) := by
      apply squeeze_zero' _ _ hConst
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        have hFloor := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity : 0 ≤ a*T/d))
        have h := (div_le_iff₀ hT).mpr hFloor
        linear_combination h
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        have hFloor := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (a*T/d))
        have h := div_le_div_of_nonneg_right hFloor.le hT.le
        have hEq : (a*T)/T = a := by field_simp
        rw [hEq] at h
        linear_combination h
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ => a) atTop (𝓝 a)).sub hError
    simpa only [sub_sub_cancel,sub_zero] using h
  apply hFloor.congr'
  filter_upwards [hFull.eventually (eventually_gt_nhds hCoverage),eventually_gt_atTop (0 : ℝ)] with T hFullT hT
  have hBound := (lt_div_iff₀ hT).mp hFullT
  have hNat : ⌊a*T/d⌋₊ ≤ profileRoundBandCount S T := Nat.floor_le_of_le
    ((div_le_iff₀ hd).mpr (by nlinarith only [hBound]))
  simp only [profileTargetHighCount,d,min_eq_right hNat]

end KacSecondMomentLimitSet
