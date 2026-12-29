import KacSecondMomentLimitSet.ProfileRoundBandCount
import KacSecondMomentLimitSet.DyadicLagCoordinates
import KacFiniteMomentLimitSet.DyadicAnalyticScales

set_option autoImplicit false

open Filter KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

theorem profile_round_last_center_bound {S : ℕ} (hS : 1 ≤ S) :
    ∀ᶠ T : ℝ in atTop,
      ((1/2)*Real.log 2)*(profileRoundFirstIndex T+S*profileRoundBandCount S T : ℕ) ≤ T/2-Real.log T := by
  filter_upwards [profile_round_band_count_geometry hS] with T hT
  push_cast
  dsimp only [profileRoundAvailable] at hT
  nlinarith only [hT.1]

theorem profile_round_last_lag_bound {S : ℕ} (hS : 1 ≤ S) :
    ∀ᶠ j : ℕ in atTop,
      profileBandLagStart (profileRoundFirstIndex (dyadicLogScale j)) S
        (profileRoundBandCount S (dyadicLogScale j)) ≤ 2^j := by
  filter_upwards [dyadicLogScale_tendsto.eventually (profile_round_last_center_bound hS),
    dyadicLogScale_tendsto.eventually (eventually_ge_atTop (1 : ℝ))] with j hCenter hT
  have hLog : 0 ≤ Real.log (dyadicLogScale j) := Real.log_nonneg hT
  have hBound : (profileRoundFirstIndex (dyadicLogScale j)+S*profileRoundBandCount S (dyadicLogScale j) : ℕ) ≤ j := by
    have hLogScale : dyadicLogScale j = (j : ℝ)*Real.log 2 := by
      dsimp only [dyadicLogScale]
      rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    have hQBound : ((1/2)*Real.log 2)*((profileRoundFirstIndex (dyadicLogScale j)+S*profileRoundBandCount S (dyadicLogScale j) : ℕ) : ℝ) ≤
        ((1/2)*Real.log 2)*(j : ℝ) := by nlinarith only [hCenter,hLog,hLogScale]
    have hReal : ((profileRoundFirstIndex (dyadicLogScale j)+S*profileRoundBandCount S (dyadicLogScale j) : ℕ) : ℝ) ≤ (j : ℝ) :=
      (mul_le_mul_iff_of_pos_left (by positivity : 0 < (1/2)*Real.log 2)).mp hQBound
    exact Nat.cast_le.mp hReal
  exact pow_le_pow_right₀ (by norm_num) hBound

theorem profile_round_base_eventually (R : ℝ) (k₀ : ℕ) :
    ∀ᶠ j : ℕ in atTop, k₀ ≤ profileRoundFirstIndex (dyadicLogScale j) ∧
      2 ≤ ((1/2)*Real.log 2)*(profileRoundFirstIndex (dyadicLogScale j) : ℝ)+R := by
  filter_upwards [(profile_round_first_index_tendsto.comp dyadicLogScale_tendsto).eventually (eventually_ge_atTop k₀),
    (Real.tendsto_sqrt_atTop.comp dyadicLogScale_tendsto).eventually (eventually_ge_atTop (2-R))] with j hk hCenter
  dsimp only [Function.comp_apply] at hk hCenter
  exact ⟨hk,by linarith only [hCenter,profile_round_first_center_lower (dyadicLogScale j)]⟩

end KacSecondMomentLimitSet
