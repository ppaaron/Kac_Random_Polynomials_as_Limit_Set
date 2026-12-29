import KacSecondMomentLimitSet.ProfileRoundFirstScale

set_option autoImplicit false

open Filter KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

noncomputable def profileRoundAvailable (T : ℝ) : ℝ :=
  T/2-Real.log T-((1/2)*Real.log 2)*(profileRoundFirstIndex T : ℝ)

noncomputable def profileRoundBandCount (S : ℕ) (T : ℝ) : ℕ :=
  ⌊profileRoundAvailable T/(((1/2)*Real.log 2)*(S : ℝ))⌋₊

theorem profile_round_available_div_half :
    Tendsto (fun T : ℝ => profileRoundAvailable T/T) atTop (𝓝 (1/2)) := by
  have hLog : Tendsto (fun T : ℝ => Real.log T/T) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  have hHalf : Tendsto (fun T : ℝ => (T/2)/T) atTop (𝓝 (1/2)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    field_simp
  simpa only [profileRoundAvailable,sub_div,sub_zero] using
    (hHalf.sub hLog).sub profile_round_first_center_div_zero

theorem profile_round_available_tendsto : Tendsto profileRoundAvailable atTop atTop := by
  apply tendsto_atTop_mono' _ (show ∀ᶠ T : ℝ in atTop, T/4 ≤ profileRoundAvailable T from ?_)
    (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4))
  filter_upwards [profile_round_available_div_half.eventually
    (eventually_ge_nhds (by norm_num : (1/4 : ℝ) < 1/2)),eventually_gt_atTop (0 : ℝ)] with T hBound hT
  have h := (le_div_iff₀ hT).mp hBound
  linarith only [h]

theorem profile_round_band_count_geometry {S : ℕ} (hS : 1 ≤ S) :
    ∀ᶠ T : ℝ in atTop,
      (((1/2)*Real.log 2)*(S : ℝ))*(profileRoundBandCount S T : ℝ) ≤ profileRoundAvailable T ∧
      profileRoundAvailable T < (((1/2)*Real.log 2)*(S : ℝ))*((profileRoundBandCount S T : ℝ)+1) := by
  have hw : 0 < ((1/2)*Real.log 2)*(S : ℝ) := by positivity
  filter_upwards [profile_round_available_tendsto.eventually (eventually_ge_atTop (0 : ℝ))] with T hT
  have hLo := (le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg hT hw.le))
  have hHi := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one
    (profileRoundAvailable T/(((1/2)*Real.log 2)*(S : ℝ))))
  exact ⟨by simpa only [profileRoundBandCount,mul_comm] using hLo,
    by simpa only [profileRoundBandCount,mul_comm] using hHi⟩

theorem profile_round_band_count_tendsto {S : ℕ} (hS : 1 ≤ S) :
    Tendsto (profileRoundBandCount S) atTop atTop := by
  have hw : 0 < ((1/2)*Real.log 2)*(S : ℝ) := by positivity
  exact tendsto_nat_floor_atTop.comp (profile_round_available_tendsto.atTop_div_const hw)

theorem profile_round_band_width_div_half {S : ℕ} (hS : 1 ≤ S) :
    Tendsto (fun T : ℝ => (((1/2)*Real.log 2)*(S : ℝ))*(profileRoundBandCount S T : ℝ)/T)
      atTop (𝓝 (1/2)) := by
  let w : ℝ := ((1/2)*Real.log 2)*(S : ℝ)
  have hConst : Tendsto (fun T : ℝ => w/T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hError : Tendsto (fun T : ℝ => (profileRoundAvailable T-w*(profileRoundBandCount S T : ℝ))/T)
      atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hConst
    · filter_upwards [profile_round_band_count_geometry hS,eventually_gt_atTop (0 : ℝ)] with T hGeom hT
      exact div_nonneg (sub_nonneg.mpr hGeom.1) hT.le
    · filter_upwards [profile_round_band_count_geometry hS,eventually_gt_atTop (0 : ℝ)] with T hGeom hT
      apply div_le_div_of_nonneg_right _ hT.le
      dsimp only [w]
      linarith only [hGeom.2]
  have h := profile_round_available_div_half.sub hError
  convert h using 1
  · funext T
    dsimp only [w]
    ring
  · norm_num

end KacSecondMomentLimitSet
