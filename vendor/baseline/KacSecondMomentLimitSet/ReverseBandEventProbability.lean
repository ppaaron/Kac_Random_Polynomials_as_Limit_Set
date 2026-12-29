import KacSecondMomentLimitSet.ReverseDyadicBandCoordinates

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem measurable_reverseProfileBandVector (n k S i : ℕ) : Measurable (reverseProfileBandVector n k S i) :=
  measurable_pi_lambda _ (fun j => measurable_pi_apply _)

theorem reversed_profile_band_event_probability {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {S : ℕ} (hS : 1 ≤ S) (n k B : ℕ) (hEnd : profileBandLagStart k S B ≤ n+1)
    (A : ∀ i : Fin B, Set (Fin (profileBandLagLength k S i.val) → ℝ)) (hA : ∀ i, MeasurableSet (A i)) :
    (iidCoefficientMeasure ν).real {ξ | ∀ i : Fin B, reverseProfileBandVector n k S i.val ξ ∈ A i} =
      ∏ i : Fin B, (lagBandVectorMeasure ν (profileBandLagStart k S i.val)
        (dyadicLagBandLength (k+S*i.val) S)).real (A i) := by
  have hInd := reverse_profile_band_vectors_independent (ν := ν) hS n k B hEnd
  have h := congrArg ENNReal.toReal (hInd.measure_inter_preimage_eq_mul univ (fun i _ => hA i))
  rw [ENNReal.toReal_prod] at h
  have hSet : (⋂ i ∈ (univ : Finset (Fin B)), reverseProfileBandVector n k S i.val ⁻¹' A i) =
      {ξ | ∀ i : Fin B, reverseProfileBandVector n k S i.val ξ ∈ A i} := by ext ξ; simp
  rw [hSet] at h
  change (iidCoefficientMeasure ν).real {ξ | ∀ i : Fin B, reverseProfileBandVector n k S i.val ξ ∈ A i} =
    ∏ i : Fin B, (iidCoefficientMeasure ν).real (reverseProfileBandVector n k S i.val ⁻¹' A i) at h
  refine h.trans (Finset.prod_congr rfl (fun i hi => ?_))
  have hMap : ((iidCoefficientMeasure ν).map (reverseProfileBandVector n k S i.val)).real (A i) =
      (iidCoefficientMeasure ν).real (reverseProfileBandVector n k S i.val ⁻¹' A i) :=
    map_measureReal_apply (measurable_reverseProfileBandVector n k S i.val) (hA i)
  rw [reverse_profile_band_vector_law hS n k B hEnd i] at hMap
  exact hMap.symm

theorem measurableSet_reversed_profile_band_event (n k S B : ℕ)
    (A : ∀ i : Fin B, Set (Fin (profileBandLagLength k S i.val) → ℝ)) (hA : ∀ i, MeasurableSet (A i)) :
    MeasurableSet {ξ | ∀ i : Fin B, reverseProfileBandVector n k S i.val ξ ∈ A i} := by
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter (fun i => (measurable_reverseProfileBandVector n k S i.val) (hA i))

end KacSecondMomentLimitSet
