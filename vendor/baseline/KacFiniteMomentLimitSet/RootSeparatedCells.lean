import KacFiniteMomentLimitSet.SkippedCellSelection
import KacFiniteMomentLimitSet.GridIntervalPacking

set_option autoImplicit false

open Finset Set

namespace KacFiniteMomentLimitSet

noncomputable def rootCellCover (N : ℕ) (E : Finset ℕ) (base L : ℝ) : Finset (Fin N) := by
  classical
  exact gridCellsNearIntervals N base L L (E.image (fun j : ℕ => ((j : ℝ), (j : ℝ))))

theorem rootCellCover_card_le {N : ℕ} (E : Finset ℕ) (base : ℝ) {L : ℝ} (hL : 0 < L) :
    (rootCellCover N E base L).card ≤ 4 * E.card := by
  classical
  let S := E.image (fun j : ℕ => ((j : ℝ), (j : ℝ)))
  have hS : ∀ p ∈ S, p.1 ≤ p.2 ∧ p.2 - p.1 ≤ (0 : ℝ) := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨le_rfl, by simp only [sub_self, le_refl]⟩
  have hSCard : S.card = E.card := Finset.card_image_of_injective _ (fun i j hij =>
    Nat.cast_injective (congrArg Prod.fst hij))
  have h := gridCellsNearIntervals_card_le (N := N) (a := base) hL hL.le S hS
  have hConst : ((0 : ℝ) + 2 * L) / L + 2 = 4 := by field_simp <;> ring
  rw [hConst, hSCard] at h
  have hNat : (rootCellCover N E base L).card ≤ E.card * 4 := by exact_mod_cast h
  simpa only [Nat.mul_comm] using hNat

theorem outside_rootCellCover_distance {N : ℕ} (E : Finset ℕ) (base L : ℝ)
    {i : Fin N} (hi : i ∉ rootCellCover N E base L) {x : ℝ}
    (hx : x ∈ Icc (realIntervalCellLeft base L i.val) (realIntervalCellLeft base L i.val + L)) :
    ∀ j ∈ E, L ≤ |x - (j : ℝ)| := by
  classical
  intro j hj
  by_contra hNot
  have hAbs := abs_lt.mp (lt_of_not_ge hNot)
  have hp : ((j : ℝ), (j : ℝ)) ∈ E.image (fun j : ℕ => ((j : ℝ), (j : ℝ))) :=
    Finset.mem_image_of_mem _ hj
  have hX : x ∈ Icc ((j : ℝ) - L) ((j : ℝ) + L) :=
    ⟨by linarith only [hAbs.1], by linarith only [hAbs.2]⟩
  exact hi (cell_meeting_expanded_interval_mem_grid hp hx hX)

theorem exists_ordered_root_separated_cells (E : Finset ℕ) (d : ℕ) (base : ℝ) {L : ℝ} (hL : 0 < L) :
    ∃ f : Fin d → ℕ, StrictMono f ∧ ∀ i,
      f i < d + 4 * E.card ∧ ∀ x ∈ Icc (realIntervalCellLeft base L (f i))
        (realIntervalCellLeft base L (f i) + L), ∀ j ∈ E, L ≤ |x - (j : ℝ)| := by
  classical
  let N := d + 4 * E.card
  let C := rootCellCover N E base L
  let B : Finset ℕ := C.image Fin.val
  have hBCard : B.card = C.card := Finset.card_image_of_injective _ Fin.val_injective
  have hN : d + B.card ≤ N := by
    rw [hBCard]
    exact Nat.add_le_add_left (rootCellCover_card_le E base hL) d
  obtain ⟨f, hf, hF⟩ := exists_ordered_cells_avoiding B d N hN
  refine ⟨f, hf, ?_⟩
  intro i
  refine ⟨(hF i).1, ?_⟩
  intro x hx
  have hOutside : (⟨f i, (hF i).1⟩ : Fin N) ∉ C := fun h =>
    (hF i).2 (Finset.mem_image_of_mem Fin.val h)
  exact outside_rootCellCover_distance E base L hOutside hx

end KacFiniteMomentLimitSet
