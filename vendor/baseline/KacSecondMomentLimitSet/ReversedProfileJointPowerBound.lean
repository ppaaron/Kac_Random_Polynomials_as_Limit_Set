import KacSecondMomentLimitSet.ReversedProfileJointFreshBound
import KacSecondMomentLimitSet.FreshBandOmissionCount
import KacSecondMomentLimitSet.ProfileOmissionExponent

set_option autoImplicit false

open MeasureTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem reversed_profile_joint_power_bound {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {S : ℕ} (hS : 1 ≤ S) (n h k B K : ℕ) (hh : 0 < h) (hHK : h ≤ K)
    (hEnd : profileBandLagStart k S B ≤ n+1) (hTop : profileBandLagStart k S B ≤ K)
    (A : ∀ i : Fin B, Set (Fin (profileBandLagLength k S i.val) → ℝ)) (hA : ∀ i, MeasurableSet (A i))
    {pmin : ℝ} (hpmin : 0 < pmin) (hpOne : pmin ≤ 1) (hLower : ∀ i : Fin B, pmin ≤
      (lagBandVectorMeasure ν (profileBandLagStart k S i.val) (dyadicLagBandLength (k+S*i.val) S)).real (A i)) :
    let r : ℝ := (-Real.log pmin)/((S : ℝ)*Real.log 2)
    (iidCoefficientMeasure ν).real
      ({ξ | ∀ i : Fin B, reverseProfileBandVector n k S i.val ξ ∈ A i} ∩
        {ξ | ∀ i : Fin B, reverseProfileBandVector (n+h) k S i.val ξ ∈ A i}) ≤
      (1/pmin)*(∏ i : Fin B, (lagBandVectorMeasure ν (profileBandLagStart k S i.val)
        (dyadicLagBandLength (k+S*i.val) S)).real (A i))^2*(K : ℝ)^r*(h : ℝ)^(-r) := by
  dsimp only
  let w : ℝ := (S : ℝ)*Real.log 2
  let r : ℝ := (-Real.log pmin)/w
  let F := profileFreshBands k S B h
  let p : ℝ := ∏ i : Fin B, (lagBandVectorMeasure ν (profileBandLagStart k S i.val)
    (dyadicLagBandLength (k+S*i.val) S)).real (A i)
  have hw : 0 < w := mul_pos (Nat.cast_pos.mpr (by omega : 0 < S)) (Real.log_pos (by norm_num))
  have hFresh (i : Fin B) (hi : i ∈ F) : profileBandLagStart k S (i.val+1) ≤ h := (mem_filter.mp hi).2
  have hJoint := reversed_profile_joint_omission_bound hS n h k B hEnd F hFresh A hA hpmin hLower
  have hCount := fresh_profile_band_omission_count hS k B K h hh hHK hTop
  have hKReal : (0 : ℝ) < K := Nat.cast_pos.mpr (hh.trans_le hHK)
  have hhReal : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hPower := profile_omitted_power_bound hpmin hpOne hKReal hhReal hw (((univ : Finset (Fin B)) \ F).card) 1
    (by simpa only [F,w,Nat.cast_one] using hCount)
  simp only [pow_one,Nat.cast_one] at hPower
  have hRatio : ((K : ℝ)/(h : ℝ))^r = (K : ℝ)^r*(h : ℝ)^(-r) := by
    rw [Real.div_rpow hKReal.le hhReal.le,Real.rpow_neg hhReal.le,div_eq_mul_inv]
  change (iidCoefficientMeasure ν).real (_ ∩ _) ≤ (1/pmin)*p^2*(K : ℝ)^r*(h : ℝ)^(-r)
  change (iidCoefficientMeasure ν).real (_ ∩ _) ≤ p^2/pmin^((univ : Finset (Fin B)) \ F).card at hJoint
  calc
    _ ≤ p^2/pmin^((univ : Finset (Fin B)) \ F).card := hJoint
    _ = p^2*(1/pmin^((univ : Finset (Fin B)) \ F).card) := by ring
    _ ≤ p^2*((1/pmin)*((K : ℝ)/(h : ℝ))^r) := mul_le_mul_of_nonneg_left hPower (sq_nonneg p)
    _ = _ := by rw [hRatio]; ring

end KacSecondMomentLimitSet
