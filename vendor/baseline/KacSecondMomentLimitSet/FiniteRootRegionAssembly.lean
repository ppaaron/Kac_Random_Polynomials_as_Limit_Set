import KacLimitSet2611.KacOriginBandRootCover
import Mathlib.Data.Set.Card.Arithmetic

set_option autoImplicit false

open Polynomial Set Finset
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem real_root_count_iUnion_disjoint {ι : Type*} [Fintype ι] (P : ℝ[X])
    (S : ι → Set ℝ) (hDisj : Pairwise (fun i j => Disjoint (S i) (S j))) :
    KacLimitSet2611.realRootCount P (⋃ i, S i) = ∑ i, KacLimitSet2611.realRootCount P (S i) := by
  classical
  by_cases hP : P = 0
  · simp only [hP,KacLimitSet2611.realRootCount_zero,sum_const_zero]
  simp only [KacLimitSet2611.realRootCount_eq_ncard_isRoot hP]
  have hSet : {x | x ∈ ⋃ i, S i ∧ P.IsRoot x} = ⋃ i, {x | x ∈ S i ∧ P.IsRoot x} := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,exists_and_right]
  rw [hSet]
  have hFinite (i : ι) : {x | x ∈ S i ∧ P.IsRoot x}.Finite :=
    (Polynomial.finite_setOf_isRoot hP).subset (fun _ h => h.2)
  have hRootDisj : Pairwise (fun i j => Disjoint {x | x ∈ S i ∧ P.IsRoot x} {x | x ∈ S j ∧ P.IsRoot x}) := by
    intro i j hij
    exact (hDisj hij).mono (fun _ h => h.1) (fun _ h => h.1)
  simpa only [finsum_eq_sum_of_fintype] using Set.ncard_iUnion_of_finite hFinite hRootDisj

theorem sum_real_root_count_le_of_disjoint {ι : Type*} [Fintype ι] (P : ℝ[X])
    (S : ι → Set ℝ) (hDisj : Pairwise (fun i j => Disjoint (S i) (S j)))
    {A : Set ℝ} (hSub : ∀ i, S i ⊆ A) :
    (∑ i, KacLimitSet2611.realRootCount P (S i)) ≤ KacLimitSet2611.realRootCount P A := by
  rw [←real_root_count_iUnion_disjoint P S hDisj]
  exact KacLimitSet2611.realRootCount_mono P (Set.iUnion_subset hSub)

theorem real_root_count_le_two_region_sums {ι χ : Type*} [Fintype ι]
    (P : ℝ[X]) (S : ι → Set ℝ) (F : Finset χ) (G : χ → Set ℝ)
    {A : Set ℝ} (hCover : A ⊆ (⋃ i, S i) ∪ ⋃ j ∈ F, G j) :
    KacLimitSet2611.realRootCount P A ≤
      (∑ i, KacLimitSet2611.realRootCount P (S i)) + ∑ j ∈ F, KacLimitSet2611.realRootCount P (G j) := by
  have hFirst : KacLimitSet2611.realRootCount P (⋃ i, S i) ≤ ∑ i, KacLimitSet2611.realRootCount P (S i) := by
    simpa using KacLimitSet2611.realRootCount_union_finset_le_sum P (univ : Finset ι) S
  exact (KacLimitSet2611.realRootCount_mono P hCover).trans
    ((KacLimitSet2611.realRootCount_union_le P _ _).trans (Nat.add_le_add hFirst
      (KacLimitSet2611.realRootCount_union_finset_le_sum P F G)))

end KacSecondMomentLimitSet
