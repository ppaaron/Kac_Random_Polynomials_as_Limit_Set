import KacSecondMomentLimitSet.ProfileDensityCalibration

set_option autoImplicit false

open Filter KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 3000000 in
theorem profile_round_accuracy_budget {S : ℕ} (hS : 1 ≤ S) {a c L τ ε₀ ε : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hL : 0 < L)
    (hCoverage : a < c*L/(((1/2)*Real.log 2)*(S : ℝ)))
    (hSlack : τ*L/(((1/2)*Real.log 2)*(S : ℝ))+2*ε₀ < ε) :
    ∀ᶠ T : ℝ in atTop,
      2*τ*L*(profileRoundBandCount S T : ℝ)+2*ε₀*(T+Real.log 2)+
        |2*c*L*(profileTargetHighCount S a c L T : ℝ)-a*T|+a*Real.log 4 < ε*T := by
  let target (T : ℝ) := 2*c*L*(profileTargetHighCount S a c L T : ℝ)
  have hTarget := profile_target_count_div_limit hS ha hc hL hCoverage
  have hAbs : Tendsto (fun T : ℝ => |target T-a*T|/T) atTop (𝓝 0) := by
    have h := (hTarget.sub_const a).abs
    apply (show Tendsto _ atTop (𝓝 (0 : ℝ)) by simpa only [sub_self,abs_zero] using h).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    change |target T/T-a| = |target T-a*T|/T
    have hIdentity : target T/T-a = (target T-a*T)/T := by field_simp
    rw [hIdentity,abs_div,abs_of_pos hT]
  have hTau : Tendsto (fun T : ℝ => (2*τ*L*(profileRoundBandCount S T : ℝ))/T) atTop
      (𝓝 (τ*L/(((1/2)*Real.log 2)*(S : ℝ)))) := by
    have h := (profile_round_band_count_div_limit hS).const_mul (2*τ*L)
    convert h using 1
    · funext T; ring
    · ring
  have hEdge : Tendsto (fun T : ℝ => (2*ε₀*(T+Real.log 2))/T) atTop (𝓝 (2*ε₀)) := by
    have hConst : Tendsto (fun T : ℝ => (2*ε₀*Real.log 2)/T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h := hConst.const_add (2*ε₀)
    apply (show Tendsto _ atTop (𝓝 (2*ε₀)) by simpa only [add_zero] using h).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    field_simp
  have hConst : Tendsto (fun T : ℝ => (a*Real.log 4)/T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h := ((hTau.add hEdge).add hAbs).add hConst
  have hLimit : Tendsto (fun T : ℝ =>
      (2*τ*L*(profileRoundBandCount S T : ℝ)+2*ε₀*(T+Real.log 2)+
        |target T-a*T|+a*Real.log 4)/T) atTop
      (𝓝 (τ*L/(((1/2)*Real.log 2)*(S : ℝ))+2*ε₀)) := by
    simpa only [add_div,add_zero] using h
  filter_upwards [hLimit.eventually (eventually_lt_nhds hSlack),eventually_gt_atTop (0 : ℝ)] with T hBudget hT
  exact (div_lt_iff₀ hT).mp hBudget

end KacSecondMomentLimitSet
