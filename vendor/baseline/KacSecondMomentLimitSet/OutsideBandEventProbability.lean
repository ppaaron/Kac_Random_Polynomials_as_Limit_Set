import KacSecondMomentLimitSet.OutsideBandCoordinates
import KacSecondMomentLimitSet.FiniteLagBandVector
import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem outside_and_band_event_probability {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {S : ℕ} (hS : 1 ≤ S) (k B : ℕ) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, j < 2^k ∨ profileBandLagStart k S B ≤ j)
    {C : Set (J → ℝ)} (hC : MeasurableSet C)
    (A : ∀ i : Fin B, Set (Fin (profileBandLagLength k S i.val) → ℝ)) (hA : ∀ i, MeasurableSet (A i)) :
    (iidCoefficientMeasure ν).real ((finiteSetVector J ⁻¹' C) ∩
      {ξ | ∀ i : Fin B, lagBandVector (profileBandLagStart k S i.val) (dyadicLagBandLength (k+S*i.val) S) ξ ∈ A i}) =
      (finiteSetVectorMeasure ν J).real C*∏ i : Fin B,
        (lagBandVectorMeasure ν (profileBandLagStart k S i.val) (dyadicLagBandLength (k+S*i.val) S)).real (A i) := by
  classical
  let X (i : Option (Fin B)) (ξ : ℕ → ℝ) (j : outsideBandDimension k S B J i) : ℝ := ξ (outsideBandIndex k S B J i j)
  let D : (i : Option (Fin B)) → Set (outsideBandDimension k S B J i → ℝ)
    | none => C
    | some i => A i
  have hD (i : Option (Fin B)) : MeasurableSet (D i) := by cases i <;> first | exact hC | exact hA _
  have hInd : iIndepFun X (iidCoefficientMeasure ν) := outside_and_band_vectors_independent hS k B J hJ
  have hProb := congrArg ENNReal.toReal (hInd.measure_inter_preimage_eq_mul univ (fun i _ => hD i))
  rw [ENNReal.toReal_prod,Fintype.prod_option] at hProb
  have hSet : (⋂ i ∈ (univ : Finset (Option (Fin B))), X i ⁻¹' D i) =
      (finiteSetVector J ⁻¹' C) ∩ {ξ | ∀ i : Fin B,
        lagBandVector (profileBandLagStart k S i.val) (dyadicLagBandLength (k+S*i.val) S) ξ ∈ A i} := by
    ext ξ
    simp only [Set.mem_iInter,Finset.mem_univ,forall_const,Set.mem_inter_iff,Set.mem_preimage,Set.mem_setOf_eq,Option.forall]
    rfl
  rw [hSet] at hProb
  change (iidCoefficientMeasure ν).real (_ ∩ _) = (iidCoefficientMeasure ν).real (finiteSetVector J ⁻¹' C)*
    ∏ i : Fin B, (iidCoefficientMeasure ν).real
      (lagBandVector (profileBandLagStart k S i.val) (dyadicLagBandLength (k+S*i.val) S) ⁻¹' A i) at hProb
  have hOutside : (iidCoefficientMeasure ν).real (finiteSetVector J ⁻¹' C) = (finiteSetVectorMeasure ν J).real C :=
    (map_measureReal_apply (continuous_finiteSetVector J).measurable hC).symm
  rw [hOutside] at hProb
  refine hProb.trans (congrArg (fun v : ℝ => (finiteSetVectorMeasure ν J).real C*v)
    (Finset.prod_congr rfl (fun i hi => ?_)))
  exact (map_measureReal_apply (continuous_lagBandVector _ _).measurable (hA i)).symm

theorem outside_and_band_event_probability_lower {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {S : ℕ} (hS : 1 ≤ S) (k B : ℕ) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, j < 2^k ∨ profileBandLagStart k S B ≤ j)
    {C : Set (J → ℝ)} (hC : MeasurableSet C) (hHalf : (1/2 : ℝ) ≤ (finiteSetVectorMeasure ν J).real C)
    (A : ∀ i : Fin B, Set (Fin (profileBandLagLength k S i.val) → ℝ)) (hA : ∀ i, MeasurableSet (A i)) :
    (∏ i : Fin B, (lagBandVectorMeasure ν (profileBandLagStart k S i.val)
      (dyadicLagBandLength (k+S*i.val) S)).real (A i))/2 ≤
      (iidCoefficientMeasure ν).real ((finiteSetVector J ⁻¹' C) ∩
        {ξ | ∀ i : Fin B, lagBandVector (profileBandLagStart k S i.val) (dyadicLagBandLength (k+S*i.val) S) ξ ∈ A i}) := by
  rw [outside_and_band_event_probability hS k B J hJ hC A hA]
  have hProduct : 0 ≤ ∏ i : Fin B, (lagBandVectorMeasure ν (profileBandLagStart k S i.val)
      (dyadicLagBandLength (k+S*i.val) S)).real (A i) := Finset.prod_nonneg (fun i _ => measureReal_nonneg)
  have h := mul_le_mul_of_nonneg_right hHalf hProduct
  nlinarith only [h]

end KacSecondMomentLimitSet
