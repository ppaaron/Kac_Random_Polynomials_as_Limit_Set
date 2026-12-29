import KacFiniteMomentLimitSet.RealIntervalCells
import Mathlib.Data.Set.Card.Arithmetic

set_option autoImplicit false

open Set Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem finite_root_cover_count {ι : Type*} [Fintype ι] {f : ℝ → ℝ} {a b : ℝ}
    (l r : ι → ℝ)
    (hCover : ∀ t ∈ Icc a b, ∃ i, t ∈ Icc (l i) (r i))
    (hFinite : ∀ i, {t | t ∈ Icc (l i) (r i) ∧ f t = 0}.Finite) :
    {t | t ∈ Icc a b ∧ f t = 0}.Finite ∧
      {t | t ∈ Icc a b ∧ f t = 0}.ncard ≤
        ∑ i, {t | t ∈ Icc (l i) (r i) ∧ f t = 0}.ncard := by
  let S (i : ι) : Set ℝ := {t | t ∈ Icc (l i) (r i) ∧ f t = 0}
  have hU : (⋃ i, S i).Finite := Set.finite_iUnion hFinite
  have hSub : {t | t ∈ Icc a b ∧ f t = 0} ⊆ ⋃ i, S i := by
    rintro t ⟨ht, hz⟩
    obtain ⟨i, hi⟩ := hCover t ht
    exact mem_iUnion.mpr ⟨i, hi, hz⟩
  exact ⟨hU.subset hSub, (Set.ncard_le_ncard hSub hU).trans (Set.ncard_iUnion_le_of_fintype S)⟩

theorem equally_spaced_intervals_cover {a L : ℝ} (hL : 0 < L) {m : ℕ}
    (hm : 0 < m) {t : ℝ} (ht : t ∈ Icc a (a + L * (m : ℝ))) :
    ∃ i : Fin m, t ∈ Icc (realIntervalCellLeft a L i.val) (realIntervalCellLeft a L i.val + L) := by
  let j : ℕ := min ⌊(t - a) / L⌋₊ (m - 1)
  have hj : j < m := (min_le_right _ _).trans_lt (Nat.sub_lt hm (by decide))
  refine ⟨⟨j, hj⟩, ?_, ?_⟩
  · have hFloor := Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.1) hL.le)
    have hCast : (j : ℝ) ≤ (⌊(t - a) / L⌋₊ : ℝ) := Nat.cast_le.mpr (min_le_left _ _)
    have h := (le_div_iff₀ hL).mp (hCast.trans hFloor)
    change a + L * (j : ℝ) ≤ t
    nlinarith only [h]
  · by_cases hLast : j = m - 1
    · have hNat : j + 1 = m := by omega
      have hReal : (j : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hNat
      change t ≤ a + L * (j : ℝ) + L
      have h := ht.2
      rw [← hReal, mul_add, mul_one] at h
      simpa only [add_assoc] using h
    · have hFirst : j = ⌊(t - a) / L⌋₊ := by
        dsimp only [j] at hLast ⊢
        omega
      have h := (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one ((t - a) / L))
      rw [← hFirst] at h
      change t ≤ a + L * (j : ℝ) + L
      nlinarith only [h]

theorem root_count_equally_spaced_cover {f : ℝ → ℝ} {a L : ℝ} (hL : 0 < L) {m q : ℕ}
    (hm : 0 < m)
    (hCells : ∀ i : Fin m,
      {t | t ∈ Icc (realIntervalCellLeft a L i.val) (realIntervalCellLeft a L i.val + L) ∧ f t = 0}.Finite ∧
        {t | t ∈ Icc (realIntervalCellLeft a L i.val) (realIntervalCellLeft a L i.val + L) ∧ f t = 0}.ncard ≤ q) :
    {t | t ∈ Icc a (a + L * (m : ℝ)) ∧ f t = 0}.Finite ∧
      {t | t ∈ Icc a (a + L * (m : ℝ)) ∧ f t = 0}.ncard ≤ m * q := by
  have h := finite_root_cover_count (fun i : Fin m => realIntervalCellLeft a L i.val)
    (fun i => realIntervalCellLeft a L i.val + L)
    (fun _ ht => equally_spaced_intervals_cover hL hm ht) (fun i => (hCells i).1)
  refine ⟨h.1, h.2.trans ?_⟩
  calc
    _ ≤ ∑ _i : Fin m, q := sum_le_sum (fun i _ => (hCells i).2)
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]

end KacFiniteMomentLimitSet
