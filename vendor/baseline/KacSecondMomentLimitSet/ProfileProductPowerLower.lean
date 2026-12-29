import KacSecondMomentLimitSet.FreshBandOmissionCount

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem profile_family_product_power_lower {B : ℕ} (p : Fin B → ℝ) {pmin K w : ℝ}
    (hpmin : 0 < pmin) (hpOne : pmin ≤ 1) (hp : ∀ i, pmin ≤ p i)
    (hK : 0 < K) (hw : 0 < w) (hWidth : (B : ℝ)*w ≤ Real.log K) :
    K^(-((-Real.log pmin)/w)) ≤ ∏ i : Fin B, p i := by
  have hLog : Real.log pmin ≤ 0 := Real.log_nonpos hpmin.le hpOne
  have hB : (B : ℝ) ≤ Real.log K/w := (le_div_iff₀ hw).mpr hWidth
  have hScaled := mul_le_mul_of_nonpos_right hB hLog
  have hProduct : pmin^B ≤ ∏ i : Fin B, p i := by
    have h := Finset.prod_le_prod (s := (univ : Finset (Fin B))) (fun _ _ => hpmin.le) (fun i _ => hp i)
    simpa only [prod_const,card_univ,Fintype.card_fin] using h
  calc
    _ = Real.exp ((Real.log K/w)*Real.log pmin) := by rw [Real.rpow_def_of_pos hK]; congr 1; ring
    _ ≤ Real.exp ((B : ℝ)*Real.log pmin) := Real.exp_le_exp.mpr hScaled
    _ = pmin^B := by rw [Real.exp_nat_mul,Real.exp_log hpmin]
    _ ≤ _ := hProduct

theorem dyadic_profile_product_power_lower {S : ℕ} (hS : 1 ≤ S) (k B K : ℕ)
    (hTop : profileBandLagStart k S B ≤ K) (p : Fin B → ℝ) {pmin : ℝ}
    (hpmin : 0 < pmin) (hpOne : pmin ≤ 1) (hp : ∀ i, pmin ≤ p i) :
    (K : ℝ)^(-((-Real.log pmin)/((S : ℝ)*Real.log 2))) ≤ ∏ i : Fin B, p i := by
  have hTopPos : 0 < profileBandLagStart k S B := pow_pos (by norm_num) _
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (hTopPos.trans_le hTop)
  have hw : 0 < (S : ℝ)*Real.log 2 := mul_pos (Nat.cast_pos.mpr (by omega : 0 < S)) (Real.log_pos (by norm_num))
  have hBound := Real.log_le_log (Nat.cast_pos.mpr hTopPos : (0 : ℝ) < profileBandLagStart k S B)
    (Nat.cast_le.mpr hTop : (profileBandLagStart k S B : ℝ) ≤ K)
  rw [profile_band_lag_start_log] at hBound
  push_cast at hBound
  have hExtra := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  apply profile_family_product_power_lower p hpmin hpOne hp hK hw
  nlinarith only [hBound,hExtra]

end KacSecondMomentLimitSet
