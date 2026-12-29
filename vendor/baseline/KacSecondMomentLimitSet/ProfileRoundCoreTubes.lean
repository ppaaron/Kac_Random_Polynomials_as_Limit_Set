import KacSecondMomentLimitSet.ProfileRoundLagBound
import KacSecondMomentLimitSet.ProfileBandParameters
import KacSecondMomentLimitSet.CoreUnitWindow

set_option autoImplicit false

open Filter KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

theorem profile_round_core_tubes {κ L ρ : ℝ} (hL : 0 ≤ L) (hρ : ρ ≤ 1/16) :
    ∀ᶠ j : ℕ in atTop,
      ∀ i : Fin (profileRoundBandCount (profileBandStep κ L) (dyadicLogScale j)),
      ∀ z ∈ closedRealTube
        (((1/2)*Real.log 2)*(profileRoundFirstIndex (dyadicLogScale j)+profileBandStep κ L*i.val : ℕ)+profileBandGuard κ L)
        (((1/2)*Real.log 2)*(profileRoundFirstIndex (dyadicLogScale j)+profileBandStep κ L*i.val : ℕ)+profileBandGuard κ L+L) ρ,
        0 ≤ z.re ∧ |z.im| ≤ 1/4 ∧ z.re ≤ gaussianCoreRight (dyadicLogScale j)+ρ := by
  have hS := profile_band_step_pos (κ := κ) hL
  have hR := profile_band_guard_lower (κ := κ) hL
  filter_upwards [dyadicLogScale_tendsto.eventually (profile_round_last_center_bound hS),
    profile_round_base_eventually (profileBandGuard κ L) 0] with j hEnd hBase
  intro i z hz
  have hCoords := closed_real_tube_coordinate_bounds hz
  have hNonneg : 0 ≤ ((1/2)*Real.log 2)*(profileBandStep κ L*i.val : ℕ) := by positivity
  have hCore : 2 ≤ ((1/2)*Real.log 2)*(profileRoundFirstIndex (dyadicLogScale j)+profileBandStep κ L*i.val : ℕ)+profileBandGuard κ L := by
    have h := hBase.2
    push_cast at *
    nlinarith only [h,hNonneg]
  have hStrip := lag_band_tube_strip hCore (hρ.trans (by norm_num)) hz
  refine ⟨hStrip.1,hStrip.2,?_⟩
  have hi : (i.val : ℝ)+1 ≤ (profileRoundBandCount (profileBandStep κ L) (dyadicLogScale j) : ℝ) := by
    exact_mod_cast i.isLt
  have hMul := mul_le_mul_of_nonneg_left hi
    (show 0 ≤ ((1/2)*Real.log 2)*(profileBandStep κ L : ℝ) by positivity)
  have hWidth := profile_band_step_width κ L
  dsimp only [gaussianCoreRight]
  push_cast at *
  nlinarith only [hCoords.2.1,hEnd,hMul,hWidth,hR]

end KacSecondMomentLimitSet
