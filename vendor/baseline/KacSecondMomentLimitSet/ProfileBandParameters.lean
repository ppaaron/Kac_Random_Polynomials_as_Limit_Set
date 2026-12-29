import KacSecondMomentLimitSet.DoubleExponentialTailDominance

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacSecondMomentLimitSet

noncomputable def profileBandGuard (κ L : ℝ) : ℝ := 2*L^κ+1
noncomputable def profileBandNoise (κ L : ℝ) : ℝ := Real.exp (-L^κ)/4
noncomputable def profileBandStep (κ L : ℝ) : ℕ :=
  ⌈(L+2*profileBandGuard κ L)/((1/2)*Real.log 2)⌉₊

theorem profile_band_noise_pos (κ L : ℝ) : 0 < profileBandNoise κ L := by
  exact div_pos (Real.exp_pos _) (by norm_num)

theorem profile_band_noise_budget (κ L : ℝ) :
    4*profileBandNoise κ L = Real.exp (-(1 : ℝ)*L^κ) := by
  dsimp only [profileBandNoise]
  ring

theorem profile_band_guard_lower {κ L : ℝ} (hL : 0 ≤ L) : 1 ≤ profileBandGuard κ L := by
  dsimp only [profileBandGuard]
  linarith [Real.rpow_nonneg hL κ]

theorem profile_band_step_pos {κ L : ℝ} (hL : 0 ≤ L) : 1 ≤ profileBandStep κ L := by
  have hPositive : 0 < (L+2*profileBandGuard κ L)/((1/2)*Real.log 2) :=
    div_pos (by linarith [profile_band_guard_lower (κ := κ) hL]) (by positivity)
  exact Nat.one_le_iff_ne_zero.mpr ((Nat.ceil_pos.mpr hPositive).ne')

theorem profile_band_step_width (κ L : ℝ) :
    2*profileBandGuard κ L+L ≤ ((1/2)*Real.log 2)*(profileBandStep κ L : ℝ) := by
  have hCeil := Nat.le_ceil ((L+2*profileBandGuard κ L)/((1/2)*Real.log 2))
  have h := (div_le_iff₀ (by positivity : 0 < (1/2)*Real.log 2)).mp hCeil
  dsimp only [profileBandStep]
  nlinarith only [h]

theorem profile_band_grid_card_bound {L : ℝ} (hL : 0 ≤ L) :
    ((⌈L/(1/16 : ℝ)⌉₊+1 : ℕ) : ℝ) ≤ 18*(1+L) := by
  have hCeil := Nat.ceil_lt_add_one (by positivity : 0 ≤ L/(1/16 : ℝ))
  push_cast
  linarith only [hCeil,hL]

theorem profile_band_exponential_ratio (κ L : ℝ) :
    Real.exp (L^κ)/128 ≤ profileBandNoise κ L/(32*Real.exp (-(profileBandGuard κ L-1/4))) := by
  have hIdentity : profileBandNoise κ L/(32*Real.exp (-(profileBandGuard κ L-1/4))) =
      Real.exp (L^κ+3/4)/128 := by
    dsimp only [profileBandNoise,profileBandGuard]
    calc
      _ = (Real.exp (-L^κ)/Real.exp (-(2*L^κ+1-1/4)))/128 := by field_simp; ring
      _ = Real.exp (-L^κ-(-(2*L^κ+1-1/4)))/128 := by rw [Real.exp_sub]
      _ = _ := by congr 1; congr 1; ring
  rw [hIdentity]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

theorem eventually_profile_band_gaussian_tail_small {κ : ℝ} (hκ : 0 < κ) (D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ((⌈L/(1/16 : ℝ)⌉₊+1 : ℕ) : ℝ)*
      (8*Real.exp (1/2 : ℝ))*Real.exp
        (-profileBandNoise κ L/(32*Real.exp (-(profileBandGuard κ L-1/4)))) ≤ Real.exp (-D*L) := by
  have hTail := eventually_polynomial_double_exponential_tail (c := 1) (C := 128)
    (K := 144*Real.exp (1/2 : ℝ)) (D := D) hκ (by norm_num) (by norm_num) (by positivity) 1
  filter_upwards [hTail,eventually_ge_atTop (0 : ℝ)] with L hBound hL
  have hExp : Real.exp (-profileBandNoise κ L/(32*Real.exp (-(profileBandGuard κ L-1/4)))) ≤
      Real.exp (-Real.exp (L^κ)/128) := by
    apply Real.exp_le_exp.mpr
    simpa only [neg_div] using neg_le_neg (profile_band_exponential_ratio κ L)
  calc
    _ ≤ (18*(1+L))*(8*Real.exp (1/2 : ℝ))*Real.exp (-Real.exp (L^κ)/128) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (profile_band_grid_card_bound hL) (by positivity)) hExp
        (Real.exp_pos _).le (by positivity)
    _ = (144*Real.exp (1/2 : ℝ))*(1+L)^1*Real.exp (-Real.exp (L^κ)/128) := by ring
    _ ≤ _ := by simpa only [one_mul] using hBound

end KacSecondMomentLimitSet
