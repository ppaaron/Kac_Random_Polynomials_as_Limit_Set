import KacSecondMomentLimitSet.FiniteFamilyBadCountTail

set_option autoImplicit false

open MeasureTheory Set Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace KacSecondMomentLimitSet

theorem bad_count_eq_sum_colour_counts {Ω ι : Type*} [DecidableEq ι]
    (F : Finset ι) (E : ι → Set Ω) (c : ι → Fin 64) (sample : Ω) :
    (F.filter (fun i => sample ∈ E i)).card =
      ∑ k : Fin 64, ((F.filter (fun i => c i = k)).filter (fun i => sample ∈ E i)).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := c) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro k _
  congr 1
  ext i
  simp only [mem_filter, and_assoc, and_comm, and_left_comm]

theorem many_bad_cells_subset_colour_union {Ω ι : Type*} [DecidableEq ι]
    (F : Finset ι) (E : ι → Set Ω) (c : ι → Fin 64) (b : ℝ) :
    {sample | b ≤ ((F.filter (fun i => sample ∈ E i)).card : ℝ)} ⊆
      ⋃ k : Fin 64, {sample | b / 64 ≤
        (((F.filter (fun i => c i = k)).filter (fun i => sample ∈ E i)).card : ℝ)} := by
  classical
  intro sample hSample
  change b ≤ ((F.filter (fun i => sample ∈ E i)).card : ℝ) at hSample
  by_contra hNone
  have hSmall (k : Fin 64) :
      (((F.filter (fun i => c i = k)).filter (fun i => sample ∈ E i)).card : ℝ) < b / 64 := by
    apply lt_of_not_ge
    intro h
    exact hNone (Set.mem_iUnion.mpr ⟨k, h⟩)
  have hSum := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty : (univ : Finset (Fin 64)).Nonempty)
    (fun k _ => hSmall k)
  rw [← Nat.cast_sum, ← bad_count_eq_sum_colour_counts F E c sample] at hSum
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hSum
  linarith only [hSample, hSum]

end KacSecondMomentLimitSet
