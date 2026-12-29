import KacSecondMomentLimitSet.PrefixFreshBandProbability
import KacSecondMomentLimitSet.ProfileFreshProduct

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem reversed_profile_joint_fresh_bound {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {S : ℕ} (hS : 1 ≤ S) (n h k B : ℕ) (hEnd : profileBandLagStart k S B ≤ n+1)
    (F : Finset (Fin B)) (hFresh : ∀ i ∈ F, profileBandLagStart k S (i.val+1) ≤ h)
    (A : ∀ i : Fin B, Set (Fin (profileBandLagLength k S i.val) → ℝ)) (hA : ∀ i, MeasurableSet (A i)) :
    (iidCoefficientMeasure ν).real
      ({ξ | ∀ i : Fin B, reverseProfileBandVector n k S i.val ξ ∈ A i} ∩
        {ξ | ∀ i : Fin B, reverseProfileBandVector (n+h) k S i.val ξ ∈ A i}) ≤
      (∏ i : Fin B, (lagBandVectorMeasure ν (profileBandLagStart k S i.val)
        (dyadicLagBandLength (k+S*i.val) S)).real (A i))*
      ∏ i ∈ F, (lagBandVectorMeasure ν (profileBandLagStart k S i.val)
        (dyadicLagBandLength (k+S*i.val) S)).real (A i) := by
  let P := prefixBandProfileEvent n k S B A
  have hP : MeasurableSet P := measurableSet_prefixBandProfileEvent n k S B A hA
  have hProbability := prefix_and_fresh_band_event_probability (ν := ν) hS n h k B hEnd F hFresh hP A hA
  have hFirst : {ξ : ℕ → ℝ | (fun j : Fin (n+1) => ξ j.val) ∈ P} =
      {ξ | ∀ i : Fin B, reverseProfileBandVector n k S i.val ξ ∈ A i} := prefix_band_profile_preimage n k S B A
  rw [hFirst,reversed_profile_band_event_probability hS n k B hEnd A hA] at hProbability
  have hSub : ({ξ | ∀ i : Fin B, reverseProfileBandVector n k S i.val ξ ∈ A i} ∩
      {ξ | ∀ i : Fin B, reverseProfileBandVector (n+h) k S i.val ξ ∈ A i}) ⊆
      ({ξ | ∀ i : Fin B, reverseProfileBandVector n k S i.val ξ ∈ A i} ∩
        {ξ | ∀ i : F, reverseProfileBandVector (n+h) k S i.val.val ξ ∈ A i.val}) := by
    rintro ξ ⟨h₁,h₂⟩
    exact ⟨h₁,fun i => h₂ i.val⟩
  exact (measureReal_mono hSub).trans_eq (hProbability.trans (congrArg
    (fun x : ℝ => (∏ i : Fin B, (lagBandVectorMeasure ν (profileBandLagStart k S i.val)
      (dyadicLagBandLength (k+S*i.val) S)).real (A i))*x)
      (Finset.prod_coe_sort F (fun i : Fin B => (lagBandVectorMeasure ν (profileBandLagStart k S i.val)
        (dyadicLagBandLength (k+S*i.val) S)).real (A i)))))

theorem reversed_profile_joint_omission_bound {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {S : ℕ} (hS : 1 ≤ S) (n h k B : ℕ) (hEnd : profileBandLagStart k S B ≤ n+1)
    (F : Finset (Fin B)) (hFresh : ∀ i ∈ F, profileBandLagStart k S (i.val+1) ≤ h)
    (A : ∀ i : Fin B, Set (Fin (profileBandLagLength k S i.val) → ℝ)) (hA : ∀ i, MeasurableSet (A i))
    {pmin : ℝ} (hpmin : 0 < pmin) (hLower : ∀ i : Fin B, pmin ≤
      (lagBandVectorMeasure ν (profileBandLagStart k S i.val) (dyadicLagBandLength (k+S*i.val) S)).real (A i)) :
    (iidCoefficientMeasure ν).real
      ({ξ | ∀ i : Fin B, reverseProfileBandVector n k S i.val ξ ∈ A i} ∩
        {ξ | ∀ i : Fin B, reverseProfileBandVector (n+h) k S i.val ξ ∈ A i}) ≤
      (∏ i : Fin B, (lagBandVectorMeasure ν (profileBandLagStart k S i.val)
        (dyadicLagBandLength (k+S*i.val) S)).real (A i))^2/pmin^((univ : Finset (Fin B)) \ F).card := by
  apply joint_profile_probability_bound univ F (subset_univ F)
    (fun i : Fin B => (lagBandVectorMeasure ν (profileBandLagStart k S i.val)
      (dyadicLagBandLength (k+S*i.val) S)).real (A i)) hpmin (fun i _ => hLower i)
  exact reversed_profile_joint_fresh_bound hS n h k B hEnd F hFresh A hA

end KacSecondMomentLimitSet
