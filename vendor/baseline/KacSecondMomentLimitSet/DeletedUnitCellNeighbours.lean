import Mathlib

set_option autoImplicit false

open Set Finset

namespace KacSecondMomentLimitSet

theorem deleted_unit_cell_neighbour_cover (a : ℝ) (N M : ℕ)
    (F : Finset (Fin M)) (G : Set ℝ)
    (hCover : ∀ x ∈ Icc a (a + (N : ℝ)), x ∉ G → ∃ j ∈ F,
      x ∈ Icc (a + (j.val : ℝ)) (a + (j.val : ℝ) + 1)) :
    ∃ B : Finset (Fin N), B.card ≤ 3 * F.card ∧
      ∀ i ∉ B, Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ⊆ G := by
  classical
  let S := F.map Fin.valEmbedding
  let A := S ∪ S.image Nat.succ ∪ S.image (fun j => j - 1)
  let B : Finset (Fin N) := univ.filter (fun i => i.val ∈ A)
  have hACard : A.card ≤ 3 * F.card := by
    have h₀ : (S ∪ S.image Nat.succ).card ≤ S.card + (S.image Nat.succ).card := card_union_le _ _
    have h₁ : A.card ≤ (S ∪ S.image Nat.succ).card + (S.image (fun j => j - 1)).card := card_union_le _ _
    have h₂ : (S.image Nat.succ).card ≤ S.card := card_image_le
    have h₃ : (S.image (fun j => j - 1)).card ≤ S.card := card_image_le
    have hS : S.card = F.card := card_map _
    omega
  have hBSub : B.map Fin.valEmbedding ⊆ A := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    exact (mem_filter.mp hj).2
  have hBCard : B.card ≤ 3 * F.card := by
    have hh := Finset.card_le_card hBSub
    rw [card_map] at hh
    exact hh.trans hACard
  refine ⟨B, hBCard, ?_⟩
  intro i hi x hx
  by_contra hxG
  have hxWhole : x ∈ Icc a (a + (N : ℝ)) := by
    have hIndex : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
    exact ⟨(le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hx.1,
      by linarith only [hx.2, hIndex]⟩
  obtain ⟨j, hj, hxj⟩ := hCover x hxWhole hxG
  have hLeft : i.val ≤ j.val + 1 := by
    have hh : (i.val : ℝ) ≤ (j.val : ℝ) + 1 := by linarith only [hx.1, hxj.2]
    exact_mod_cast hh
  have hRight : j.val ≤ i.val + 1 := by
    have hh : (j.val : ℝ) ≤ (i.val : ℝ) + 1 := by linarith only [hxj.1, hx.2]
    exact_mod_cast hh
  have hjS : j.val ∈ S := mem_map.mpr ⟨j, hj, rfl⟩
  have hiA : i.val ∈ A := by
    rcases (show i.val = j.val ∨ i.val = j.val + 1 ∨ i.val = j.val - 1 by omega) with h | h | h
    · exact mem_union_left _ (mem_union_left _ (h ▸ hjS))
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨j.val, hjS, h.symm⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨j.val, hjS, h.symm⟩)
  exact hi (mem_filter.mpr ⟨Finset.mem_univ _, hiA⟩)

end KacSecondMomentLimitSet
