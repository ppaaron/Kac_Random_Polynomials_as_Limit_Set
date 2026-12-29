import KacSecondMomentLimitSet.DyadicLagCoordinates
import Mathlib

set_option autoImplicit false

open Finset

namespace KacSecondMomentLimitSet

def profileFreshBands (k S B h : ℕ) : Finset (Fin B) := univ.filter (fun i => profileBandLagStart k S (i.val+1) ≤ h)

theorem profile_band_lag_start_log (k S i : ℕ) :
    Real.log (profileBandLagStart k S i : ℝ) = ((k+S*i : ℕ) : ℝ)*Real.log 2 := by
  rw [profileBandLagStart,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]

theorem profile_band_reverse_log_offset (k S B : ℕ) (i : Fin B) :
    Real.log (profileBandLagStart k S (i.val+1) : ℝ) = Real.log (profileBandLagStart k S B : ℝ)-
      ((S : ℝ)*Real.log 2)*(B-1-i.val : ℕ) := by
  have hNat : i.val+(B-1-i.val)+1 = B := by have hi := i.isLt; omega
  have hReal : (i.val : ℝ)+(B-1-i.val : ℕ)+1 = B := by exact_mod_cast hNat
  rw [profile_band_lag_start_log,profile_band_lag_start_log]
  push_cast
  linear_combination ((S : ℝ)*Real.log 2)*hReal

set_option maxHeartbeats 3000000 in
theorem fresh_profile_band_omission_count {S : ℕ} (hS : 1 ≤ S) (k B K h : ℕ)
    (hh : 0 < h) (hHK : h ≤ K) (hTop : profileBandLagStart k S B ≤ K) :
    (((univ : Finset (Fin B)) \ profileFreshBands k S B h).card : ℝ) ≤
      1+Real.log ((K : ℝ)/(h : ℝ))/((S : ℝ)*Real.log 2) := by
  classical
  let D : Finset (Fin B) := univ \ profileFreshBands k S B h
  let w : ℝ := (S : ℝ)*Real.log 2
  let r : ℝ := Real.log ((K : ℝ)/(h : ℝ))/w
  let f (i : Fin B) : ℕ := B-1-i.val
  have hw : 0 < w := mul_pos (Nat.cast_pos.mpr (by omega : 0 < S)) (Real.log_pos (by norm_num))
  have hhReal : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hKReal : (0 : ℝ) < K := Nat.cast_pos.mpr (hh.trans_le hHK)
  have hR : 0 ≤ r := div_nonneg (Real.log_nonneg ((le_div_iff₀ hhReal).mpr
    (by simpa only [one_mul] using (Nat.cast_le.mpr hHK : (h : ℝ) ≤ K)))) hw.le
  have hOffset (i : Fin B) (hi : i ∈ D) : (f i : ℝ) < r := by
    have hNo : ¬profileBandLagStart k S (i.val+1) ≤ h := by
      intro hFresh
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,hFresh⟩)
    have hLarge := Nat.lt_of_not_ge hNo
    have hUpperPos : (0 : ℝ) < profileBandLagStart k S (i.val+1) := Nat.cast_pos.mpr (hh.trans hLarge)
    have hLogSmall : Real.log (h : ℝ) < Real.log (profileBandLagStart k S (i.val+1) : ℝ) :=
      Real.log_lt_log hhReal (Nat.cast_lt.mpr hLarge)
    have hLogTop : Real.log (profileBandLagStart k S B : ℝ) ≤ Real.log (K : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (pow_pos (by norm_num : 0 < (2 : ℕ)) _)) (Nat.cast_le.mpr hTop)
    rw [profile_band_reverse_log_offset] at hLogSmall
    dsimp only [r]
    apply (lt_div_iff₀ hw).mpr
    rw [Real.log_div hKReal.ne' hhReal.ne']
    dsimp only [f,w] at *
    nlinarith only [hLogSmall,hLogTop]
  have hMap : D.image f ⊆ range ⌈r⌉₊ := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    apply mem_range.mpr
    exact_mod_cast (hOffset i hi).trans_le (Nat.le_ceil r)
  have hInj : Set.InjOn f D := by
    intro i hi j hj hEq
    apply Fin.ext
    have hI := i.isLt
    have hJ := j.isLt
    dsimp only [f] at hEq
    omega
  have hCard : D.card ≤ ⌈r⌉₊ := by
    rw [←card_image_of_injOn hInj]
    exact (card_le_card hMap).trans_eq (card_range _)
  have hCast : (D.card : ℝ) ≤ (⌈r⌉₊ : ℝ) := Nat.cast_le.mpr hCard
  have hCeil := Nat.ceil_lt_add_one hR
  change (D.card : ℝ) ≤ 1+r
  linarith only [hCast,hCeil]

end KacSecondMomentLimitSet
