import KacSecondMomentLimitSet.PrefixFreshBandCoordinates
import KacSecondMomentLimitSet.PrefixBandProfileEvent
import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 3000000 in
theorem prefix_and_fresh_band_event_probability {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {S : ℕ} (hS : 1 ≤ S) (n h k B : ℕ) (hEnd : profileBandLagStart k S B ≤ n+1)
    (F : Finset (Fin B)) (hFresh : ∀ i ∈ F, profileBandLagStart k S (i.val+1) ≤ h)
    {P : Set (Fin (n+1) → ℝ)} (hP : MeasurableSet P)
    (A : ∀ i : Fin B, Set (Fin (profileBandLagLength k S i.val) → ℝ)) (hA : ∀ i, MeasurableSet (A i)) :
    (iidCoefficientMeasure ν).real ({ξ : ℕ → ℝ | (fun j : Fin (n+1) => ξ j.val) ∈ P} ∩
      {ξ | ∀ i : F, reverseProfileBandVector (n+h) k S i.val.val ξ ∈ A i.val}) =
      (iidCoefficientMeasure ν).real {ξ : ℕ → ℝ | (fun j : Fin (n+1) => ξ j.val) ∈ P}*
        ∏ i : F, (lagBandVectorMeasure ν (profileBandLagStart k S i.val.val)
          (dyadicLagBandLength (k+S*i.val.val) S)).real (A i.val) := by
  classical
  let X (i : Option F) (ξ : ℕ → ℝ) (j : prefixFreshBandDimension n k S B F i) : ℝ :=
    ξ (prefixFreshBandIndex n h k S B F i j)
  let C : (i : Option F) → Set (prefixFreshBandDimension n k S B F i → ℝ)
    | none => P
    | some i => A i.val
  have hC (i : Option F) : MeasurableSet (C i) := by cases i <;> first | exact hP | exact hA _
  have hInd : iIndepFun X (iidCoefficientMeasure ν) :=
    prefix_and_fresh_band_vectors_independent hS n h k B hEnd F hFresh
  have hProb := congrArg ENNReal.toReal (hInd.measure_inter_preimage_eq_mul univ (fun i _ => hC i))
  rw [ENNReal.toReal_prod,Fintype.prod_option] at hProb
  have hSet : (⋂ i ∈ (univ : Finset (Option F)), X i ⁻¹' C i) =
      {ξ : ℕ → ℝ | (fun j : Fin (n+1) => ξ j.val) ∈ P} ∩
        {ξ | ∀ i : F, reverseProfileBandVector (n+h) k S i.val.val ξ ∈ A i.val} := by
    ext ξ
    simp only [Set.mem_iInter,Finset.mem_univ,forall_const,Set.mem_inter_iff,Set.mem_preimage,Set.mem_setOf_eq,Option.forall]
    rfl
  rw [hSet] at hProb
  change (iidCoefficientMeasure ν).real (_ ∩ _) =
    (iidCoefficientMeasure ν).real {ξ : ℕ → ℝ | (fun j : Fin (n+1) => ξ j.val) ∈ P}*
      ∏ i : F, (iidCoefficientMeasure ν).real (X (some i) ⁻¹' C (some i)) at hProb
  refine hProb.trans (congrArg (fun v : ℝ =>
    (iidCoefficientMeasure ν).real {ξ : ℕ → ℝ | (fun j : Fin (n+1) => ξ j.val) ∈ P}*v)
      (Finset.prod_congr rfl (fun i hi => ?_)))
  have hMap := map_measureReal_apply (μ := iidCoefficientMeasure ν)
    (measurable_reverseProfileBandVector (n+h) k S i.val.val) (hA i.val)
  rw [reverse_profile_band_vector_law hS (n+h) k B (by omega) i.val] at hMap
  exact hMap.symm

end KacSecondMomentLimitSet
