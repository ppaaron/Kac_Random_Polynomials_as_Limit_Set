import KacSecondMomentLimitSet.ProfileBandParameters

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacSecondMomentLimitSet

theorem profile_band_outside_noise_ratio (κ L : ℝ) :
    Real.exp (-2*(profileBandGuard κ L-1/4))/(profileBandNoise κ L)^2 =
      16*Real.exp (-3/2 : ℝ)*Real.exp (-2*L^κ) := by
  have hNoise : (profileBandNoise κ L)^2 = Real.exp (-2*L^κ)/16 := by
    dsimp only [profileBandNoise]
    rw [div_pow,←Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat,show (4 : ℝ)^2 = 16 by norm_num]
    congr 1
    congr 1
    ring
  rw [hNoise]
  calc
    _ = 16*(Real.exp (-2*(profileBandGuard κ L-1/4))/Real.exp (-2*L^κ)) := by field_simp
    _ = 16*Real.exp (-2*(profileBandGuard κ L-1/4)-(-2*L^κ)) := by rw [Real.exp_sub]
    _ = _ := by rw [mul_assoc,←Real.exp_add]; congr 1; dsimp only [profileBandGuard]; ring

theorem eventually_profile_band_outside_budget_small {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, 640*((⌈L/(1/16 : ℝ)⌉₊+1 : ℕ) : ℝ)*
      Real.exp (-2*(profileBandGuard κ L-1/4))/(profileBandNoise κ L)^2 ≤ δ := by
  let K : ℝ := 640*18*16*Real.exp (-3/2 : ℝ)
  have hFirst := tendsto_linear_mul_exp_neg_rpow hκ (by norm_num : (0 : ℝ) < 2)
  have hSecond : Tendsto (fun L : ℝ => Real.exp (-2*L^κ)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_rpow_atTop hκ).const_mul_atTop (show (0 : ℝ) < 2 by norm_num))
    simpa only [neg_mul] using h
  have hSum : Tendsto (fun L : ℝ => K*((1+L)*Real.exp (-2*L^κ))) atTop (𝓝 0) := by
    have h := (hSecond.add hFirst).const_mul K
    have hFun : (fun L : ℝ => K*((1+L)*Real.exp (-2*L^κ))) =
        (fun L : ℝ => K*(Real.exp (-2*L^κ)+L*Real.exp (-2*L^κ))) := by funext L; ring
    rw [hFun]
    simpa only [add_zero,mul_zero] using h
  filter_upwards [hSum.eventually (eventually_le_nhds hδ),eventually_ge_atTop (0 : ℝ)] with L hSmall hL
  calc
    _ = (640*((⌈L/(1/16 : ℝ)⌉₊+1 : ℕ) : ℝ))*
        (Real.exp (-2*(profileBandGuard κ L-1/4))/(profileBandNoise κ L)^2) := by ring
    _ = (640*((⌈L/(1/16 : ℝ)⌉₊+1 : ℕ) : ℝ))*(16*Real.exp (-3/2 : ℝ)*Real.exp (-2*L^κ)) := by
      rw [profile_band_outside_noise_ratio]
    _ ≤ (640*(18*(1+L)))*(16*Real.exp (-3/2 : ℝ)*Real.exp (-2*L^κ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (profile_band_grid_card_bound hL) (by norm_num)) (by positivity)
    _ = K*((1+L)*Real.exp (-2*L^κ)) := by dsimp only [K]; ring
    _ ≤ δ := hSmall

end KacSecondMomentLimitSet
