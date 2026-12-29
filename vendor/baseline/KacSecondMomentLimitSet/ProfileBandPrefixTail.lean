import KacSecondMomentLimitSet.ProfileBandAsymptotics
import KacFiniteMomentLimitSet.PolynomialExpDominance

set_option autoImplicit false

open Filter KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

theorem profile_band_step_linear_bound {κ L : ℝ} (hκ : κ ≤ 1) (hL : 1 ≤ L) :
    (profileBandStep κ L : ℝ) ≤ ((7+(1/2)*Real.log 2)/((1/2)*Real.log 2))*(1+L) := by
  have hPow := Real.rpow_le_rpow_of_exponent_le hL hκ
  rw [Real.rpow_one] at hPow
  have hWidth := profile_band_step_width_upper (κ := κ) (zero_le_one.trans hL)
  dsimp only [profileBandGuard] at hWidth
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (1/2)*Real.log 2)
  have hEq : ((7+(1/2)*Real.log 2)/((1/2)*Real.log 2))*(1+L)*((1/2)*Real.log 2) =
      (7+(1/2)*Real.log 2)*(1+L) := by field_simp
  rw [hEq]
  have hQL := mul_nonneg (show 0 ≤ (1/2)*Real.log 2 by positivity) (zero_le_one.trans hL)
  nlinarith only [hWidth,hPow,hL,hQL]

theorem eventually_profile_band_prefix_tail_small {κ : ℝ} (hκ : κ < 1) (D : ℝ) :
    ∀ᶠ L : ℝ in atTop, 8*(profileBandStep κ L : ℝ)*Real.exp (-L^2/8) ≤ Real.exp (-D*L) := by
  let K : ℝ := 8*((7+(1/2)*Real.log 2)/((1/2)*Real.log 2))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  obtain ⟨H,hH,hPolynomial⟩ := exists_exp_dominates_shifted_power hK (show (0 : ℝ) < 1 by norm_num) 1
  filter_upwards [eventually_ge_atTop H,eventually_ge_atTop (8*(D+1))] with L hLH hLarge
  have hL : 1 ≤ L := hH.trans hLH
  have hLinear := profile_band_step_linear_bound hκ.le hL
  have hPrefactor : 8*(profileBandStep κ L : ℝ) ≤ Real.exp L := by
    have h := (mul_le_mul_of_nonneg_left hLinear (show (0 : ℝ) ≤ 8 by norm_num)).trans
      (by simpa only [K,pow_one,one_mul,mul_assoc] using hPolynomial L hLH)
    exact h
  have hExponent : -L^2/8 ≤ -(D+1)*L := by
    nlinarith [mul_nonneg (zero_le_one.trans hL) (sub_nonneg.mpr hLarge)]
  calc
    _ ≤ Real.exp L*Real.exp (-(D+1)*L) := mul_le_mul hPrefactor (Real.exp_le_exp.mpr hExponent)
      (Real.exp_pos _).le (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add]; congr 1; ring

end KacSecondMomentLimitSet
