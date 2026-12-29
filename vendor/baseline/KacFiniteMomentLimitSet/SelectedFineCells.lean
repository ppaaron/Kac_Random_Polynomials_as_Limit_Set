import KacFiniteMomentLimitSet.FiniteIntervalRootCover
import KacFiniteMomentLimitSet.GridCoarsening

set_option autoImplicit false

open Set Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def fineCellsAbove {N : ℕ} (B : Finset (Fin N)) (M : ℕ) : Finset (Fin (N * M)) := by
  classical
  exact (B.product (Finset.univ : Finset (Fin M))).image
    (finProdFinEquiv : Fin N × Fin M ≃ Fin (N * M))

theorem fineCellsAbove_card {N : ℕ} (B : Finset (Fin N)) (M : ℕ) :
    (fineCellsAbove B M).card = B.card * M := by
  classical
  rw [fineCellsAbove, Finset.card_image_of_injective _ finProdFinEquiv.injective,
    Finset.product_eq_sprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]

theorem fineCellsAbove_mem {N M : ℕ} {B : Finset (Fin N)} (i : Fin N) (j : Fin M) (hi : i ∈ B) :
    finProdFinEquiv (i, j) ∈ fineCellsAbove B M := by
  classical
  exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, Finset.mem_univ j⟩, rfl⟩

theorem sum_fineCellsAbove {N M : ℕ} (B : Finset (Fin N)) {α : Type*} [AddCommMonoid α]
    (f : Fin (N * M) → α) :
    ∑ q ∈ fineCellsAbove B M, f q = ∑ i ∈ B, ∑ j : Fin M, f (finProdFinEquiv (i, j)) := by
  classical
  rw [fineCellsAbove, Finset.sum_image (fun _ _ _ _ h => finProdFinEquiv.injective h),
    Finset.product_eq_sprod, Finset.sum_product]

theorem sum_ordered_finset {α β : Type*} [LinearOrder α] [AddCommMonoid β]
    (S : Finset α) (f : α → β) :
    ∑ i : Fin S.card, f (S.orderEmbOfFin rfl i) = ∑ x ∈ S, f x := by
  classical
  calc
    _ = ∑ x ∈ (univ.map (S.orderEmbOfFin rfl).toEmbedding), f x := (Finset.sum_map _ _ _).symm
    _ = _ := by rw [S.map_orderEmbOfFin_univ rfl]

theorem fine_cell_left_product {N M : ℕ} (a l : ℝ) (i : Fin N) (j : Fin M) :
    realIntervalCellLeft a l (finProdFinEquiv (i, j)).val =
      realIntervalCellLeft (realIntervalCellLeft a (l * (M : ℝ)) i.val) l j.val := by
  change realIntervalCellLeft a l (j.val + M * i.val) = _
  simp only [realIntervalCellLeft, Nat.cast_add, Nat.cast_mul]
  ring

theorem root_count_coarse_subfamily_le_fine {N M : ℕ} {a l : ℝ} {f : ℝ → ℝ}
    (hl : 0 < l) (hM : 0 < M) (B : Finset (Fin N))
    (hFinite : ∀ q ∈ fineCellsAbove B M,
      {t | t ∈ Icc (realIntervalCellLeft a l q.val) (realIntervalCellLeft a l q.val + l) ∧ f t = 0}.Finite) :
    (∀ i ∈ B, {t | t ∈ Icc (realIntervalCellLeft a (l * (M : ℝ)) i.val)
      (realIntervalCellLeft a (l * (M : ℝ)) (i.val + 1)) ∧ f t = 0}.Finite) ∧
      (∑ i ∈ B, {t | t ∈ Icc (realIntervalCellLeft a (l * (M : ℝ)) i.val)
        (realIntervalCellLeft a (l * (M : ℝ)) (i.val + 1)) ∧ f t = 0}.ncard) ≤
        ∑ q ∈ fineCellsAbove B M,
          {t | t ∈ Icc (realIntervalCellLeft a l q.val) (realIntervalCellLeft a l q.val + l) ∧ f t = 0}.ncard := by
  classical
  have hCell (i : Fin N) (hi : i ∈ B) :
      {t | t ∈ Icc (realIntervalCellLeft a (l * (M : ℝ)) i.val)
        (realIntervalCellLeft a (l * (M : ℝ)) (i.val + 1)) ∧ f t = 0}.Finite ∧
      {t | t ∈ Icc (realIntervalCellLeft a (l * (M : ℝ)) i.val)
        (realIntervalCellLeft a (l * (M : ℝ)) (i.val + 1)) ∧ f t = 0}.ncard ≤
        ∑ j : Fin M, {t | t ∈ Icc (realIntervalCellLeft a l (finProdFinEquiv (i, j)).val)
          (realIntervalCellLeft a l (finProdFinEquiv (i, j)).val + l) ∧ f t = 0}.ncard := by
    have hRight : realIntervalCellLeft a (l * (M : ℝ)) i.val + l * (M : ℝ) =
        realIntervalCellLeft a (l * (M : ℝ)) (i.val + 1) := by
      simp only [realIntervalCellLeft, Nat.cast_add, Nat.cast_one]
      ring
    have hCover : ∀ t ∈ Icc (realIntervalCellLeft a (l * (M : ℝ)) i.val)
        (realIntervalCellLeft a (l * (M : ℝ)) (i.val + 1)), ∃ j : Fin M,
        t ∈ Icc (realIntervalCellLeft a l (finProdFinEquiv (i, j)).val)
          (realIntervalCellLeft a l (finProdFinEquiv (i, j)).val + l) := by
      intro t ht
      rw [← hRight] at ht
      obtain ⟨j, hj⟩ := equally_spaced_intervals_cover hl hM ht
      exact ⟨j, by simpa only [fine_cell_left_product] using hj⟩
    exact finite_root_cover_count
      (fun j : Fin M => realIntervalCellLeft a l (finProdFinEquiv (i, j)).val)
      (fun j => realIntervalCellLeft a l (finProdFinEquiv (i, j)).val + l)
      hCover (fun j => hFinite _ (fineCellsAbove_mem i j hi))
  refine ⟨fun i hi => (hCell i hi).1, ?_⟩
  rw [sum_fineCellsAbove]
  exact Finset.sum_le_sum (fun i hi => (hCell i hi).2)

end KacFiniteMomentLimitSet
