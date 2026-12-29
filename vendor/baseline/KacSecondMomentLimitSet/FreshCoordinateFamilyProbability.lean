import KacSecondMomentLimitSet.DisjointCoordinateFamilies
import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem independent_extra_coordinate_family_probability {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {ι : Type*} [Fintype ι] (U : Finset ℕ) (S : ι → Finset ℕ)
    (hS : Pairwise (fun i j => Disjoint (S i) (S j))) (hUS : ∀ i, Disjoint U (S i))
    {A : Set (U → ℝ)} (hA : MeasurableSet A) (B : ∀ i, Set (S i → ℝ)) (hB : ∀ i, MeasurableSet (B i)) :
    (iidCoefficientMeasure ν).real ((finiteSetVector U ⁻¹' A) ∩ (⋂ i, finiteSetVector (S i) ⁻¹' B i)) =
      (finiteSetVectorMeasure ν U).real A*∏ i, (finiteSetVectorMeasure ν (S i)).real (B i) := by
  classical
  let T : Option ι → Finset ℕ
    | none => U
    | some i => S i
  let C : (i : Option ι) → Set (T i → ℝ)
    | none => A
    | some i => B i
  have hT : Pairwise (fun i j => Disjoint (T i) (T j)) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact False.elim (hij rfl)
      | some j => exact hUS j
    | some i =>
      cases j with
      | none => exact (hUS i).symm
      | some j => exact hS (fun h => hij (congrArg Option.some h))
  have hC (i : Option ι) : MeasurableSet (C i) := by cases i <;> first | exact hA | exact hB _
  have hProbability := disjoint_finite_coordinate_family_probability (ν := ν) T hT univ C (fun i _ => hC i)
  have hSet : (⋂ i ∈ (univ : Finset (Option ι)), finiteSetVector (T i) ⁻¹' C i) =
      (finiteSetVector U ⁻¹' A) ∩ (⋂ i, finiteSetVector (S i) ⁻¹' B i) := by
    ext ξ
    simp only [Set.mem_iInter,Finset.mem_univ,forall_const,Set.mem_inter_iff,Set.mem_preimage,Option.forall]
    rfl
  rw [hSet,Fintype.prod_option] at hProbability
  exact hProbability

theorem fresh_coordinate_joint_probability_upper {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {ι : Type*} [Fintype ι] (U : Finset ℕ) (S : ι → Finset ℕ)
    (hS : Pairwise (fun i j => Disjoint (S i) (S j))) (hUS : ∀ i, Disjoint U (S i))
    {A : Set (U → ℝ)} (hA : MeasurableSet A) (B : ∀ i, Set (S i → ℝ)) (hB : ∀ i, MeasurableSet (B i))
    {E : Set (ℕ → ℝ)} (hSub : E ⊆ (finiteSetVector U ⁻¹' A) ∩ (⋂ i, finiteSetVector (S i) ⁻¹' B i)) :
    (iidCoefficientMeasure ν).real E ≤ (finiteSetVectorMeasure ν U).real A*
      ∏ i, (finiteSetVectorMeasure ν (S i)).real (B i) :=
  (measureReal_mono hSub).trans_eq (independent_extra_coordinate_family_probability U S hS hUS hA B hB)

end KacSecondMomentLimitSet
