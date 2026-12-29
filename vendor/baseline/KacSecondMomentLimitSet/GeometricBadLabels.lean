import KacSecondMomentLimitSet.GeometricBlockScales

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacSecondMomentLimitSet

noncomputable def geometricBadLabels (A : ℕ → ℝ) (u : ℝ) (K : ℕ) : Finset (Bool × ℕ) := by
  classical
  exact ((range K).filter (fun k => u ≤ A k)).map geometricBlockLabelEmbedding

theorem geometricBadLabels_subset (A : ℕ → ℝ) (u : ℝ) (K : ℕ) :
    geometricBadLabels A u K ⊆ geometricBlockLabels K := by
  classical
  intro s hs
  obtain ⟨k, hk, rfl⟩ := mem_map.mp hs
  exact mem_map.mpr ⟨k, (mem_filter.mp hk).1, rfl⟩

theorem geometricBadLabels_card (A : ℕ → ℝ) (u : ℝ) (K : ℕ) :
    (geometricBadLabels A u K).card = ((range K).filter (fun k => u ≤ A k)).card := by
  classical
  exact Finset.card_map _

theorem geometricBadLabels_good_amplitude (A : ℕ → ℝ) (u : ℝ) (K : ℕ)
    {s : Bool × ℕ} (hs : s ∈ geometricBlockLabels K \ geometricBadLabels A u K) :
    A (geometricBlockLabelIndex s) ≤ u := by
  classical
  obtain ⟨hS, hNot⟩ := mem_sdiff.mp hs
  obtain ⟨k, hk, rfl⟩ := (mem_geometricBlockLabels_iff K s).mp hS
  rw [geometricBlockLabel_left_inverse]
  apply (lt_of_not_ge ?_).le
  intro hBad
  exact hNot (mem_map.mpr ⟨k, mem_filter.mpr ⟨mem_range.mpr hk, hBad⟩, rfl⟩)

theorem geometricBadLabels_sum_le (A W : ℕ → ℝ) (u : ℝ) (K : ℕ) (hW : ∀ k, 0 ≤ W k) :
    (∑ s ∈ geometricBadLabels A u K, W (geometricBlockLabelIndex s)) ≤ ∑ k ∈ range K, W k := by
  classical
  simp only [geometricBadLabels, Finset.sum_map, geometricBlockLabelEmbedding, Function.Embedding.coeFn_mk,
    geometricBlockLabel_left_inverse]
  exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k _ _ => hW k)

theorem bad_amplitude_indicator_sum_eq_card {Ω : Type*} (A : ℕ → Ω → ℝ) (u : ℝ) (K : ℕ) (sample : Ω) :
    (∑ k ∈ range K, {sample | u ≤ A k sample}.indicator (fun _ => (1 : ℝ)) sample) =
      (((range K).filter (fun k => u ≤ A k sample)).card : ℝ) := by
  classical
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Set.indicator_apply, Set.mem_setOf_eq,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

end KacSecondMomentLimitSet
