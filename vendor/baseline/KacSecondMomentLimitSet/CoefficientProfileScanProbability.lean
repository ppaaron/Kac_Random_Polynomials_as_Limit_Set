import KacSecondMomentLimitSet.ReversedProfileJointPowerBound
import KacSecondMomentLimitSet.ProfileProductPowerLower
import KacSecondMomentLimitSet.UniformScanSuccess

set_option autoImplicit false

open MeasureTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 5000000 in
theorem coefficient_profile_scan_probability_lower {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {S : ℕ} (hS : 1 ≤ S) (n k B K : ℕ) (hK : 1 ≤ K)
    (hEnd : profileBandLagStart k S B ≤ n+1) (hTop : profileBandLagStart k S B ≤ K)
    (A : ∀ i : Fin B, Set (Fin (profileBandLagLength k S i.val) → ℝ)) (hA : ∀ i, MeasurableSet (A i))
    {pmin : ℝ} (hpmin : 0 < pmin) (hpOne : pmin ≤ 1)
    (hSlack : -Real.log pmin < (S : ℝ)*Real.log 2)
    (hBandLower : ∀ i : Fin B, pmin ≤ (lagBandVectorMeasure ν (profileBandLagStart k S i.val)
      (dyadicLagBandLength (k+S*i.val) S)).real (A i))
    (E : Fin K → Set (ℕ → ℝ)) (hE : ∀ j, MeasurableSet (E j))
    (hSub : ∀ j, E j ⊆ {ξ | ∀ i : Fin B, reverseProfileBandVector (n+j.val) k S i.val ξ ∈ A i})
    (hLower : ∀ j, (∏ i : Fin B, (lagBandVectorMeasure ν (profileBandLagStart k S i.val)
      (dyadicLagBandLength (k+S*i.val) S)).real (A i))/2 ≤ (iidCoefficientMeasure ν).real (E j)) :
    let r : ℝ := (-Real.log pmin)/((S : ℝ)*Real.log 2)
    1/(4*(1+2*(1/pmin)*(1+(1-r)⁻¹))) ≤ (iidCoefficientMeasure ν).real (⋃ j : Fin K, E j) := by
  dsimp only
  let r : ℝ := (-Real.log pmin)/((S : ℝ)*Real.log 2)
  let p : ℝ := ∏ i : Fin B, (lagBandVectorMeasure ν (profileBandLagStart k S i.val)
    (dyadicLagBandLength (k+S*i.val) S)).real (A i)
  have hw : 0 < (S : ℝ)*Real.log 2 := mul_pos (Nat.cast_pos.mpr (by omega : 0 < S)) (Real.log_pos (by norm_num))
  have hr : 0 ≤ r := div_nonneg (neg_nonneg.mpr (Real.log_nonpos hpmin.le hpOne)) hw.le
  have hr₁ : r < 1 := profile_scan_exponent_lt_one hw hSlack
  have hp : 0 < p := Finset.prod_pos (fun i hi => hpmin.trans_le (hBandLower i))
  have hProduct : (K : ℝ)^(-r) ≤ p := dyadic_profile_product_power_lower hS k B K hTop _ hpmin hpOne hBandLower
  have hUpper (j : Fin K) : (iidCoefficientMeasure ν).real (E j) ≤ p :=
    (measureReal_mono (hSub j)).trans_eq (reversed_profile_band_event_probability hS (n+j.val) k B (by omega) A hA)
  have hJoint (i j : Fin K) (hij : i < j) : (iidCoefficientMeasure ν).real (E i ∩ E j) ≤
      (1/pmin)*p^2*(K : ℝ)^r*((j.val-i.val : ℕ) : ℝ)^(-r) := by
    have hNat : i.val < j.val := hij
    have hLag : 0 < j.val-i.val := by omega
    have hLagK : j.val-i.val ≤ K := by have hj := j.isLt; omega
    have hDegree : n+i.val+(j.val-i.val) = n+j.val := by omega
    have hBound := reversed_profile_joint_power_bound hS (n+i.val) (j.val-i.val) k B K hLag hLagK
      (by omega) hTop A hA hpmin hpOne hBandLower
    rw [hDegree] at hBound
    exact (measureReal_mono (Set.inter_subset_inter (hSub i) (hSub j))).trans hBound
  exact uniform_scan_success_lower hK E hE hr hr₁ hp (by positivity : 0 ≤ 1/pmin)
    hProduct hLower hUpper hJoint

end KacSecondMomentLimitSet
