import KacFiniteMomentLimitSet.RealIntervalCells
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false

open Set Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem real_grid_cell_indices_card_le {a L p q d : ℝ} (hL : 0 < L) (hd : 0 ≤ d)
    (hpq : p ≤ q) (s : Finset ℕ)
    (hs : ∀ j ∈ s, a + L * (j : ℝ) ≤ q + d ∧ p - d ≤ a + L * (j : ℝ) + L) :
    (s.card : ℝ) ≤ (q - p + 2 * d) / L + 2 := by
  classical
  by_cases hn : s.Nonempty
  · have hSub : s ⊆ Finset.Icc (s.min' hn) (s.max' hn) := by
      intro j hj
      exact Finset.mem_Icc.mpr ⟨s.min'_le j hj, s.le_max' j hj⟩
    have hCard := Finset.card_le_card hSub
    rw [Nat.card_Icc] at hCard
    have hMinMax : s.min' hn ≤ s.max' hn := s.min'_le _ (s.max'_mem hn)
    have hCardAdd : s.card + s.min' hn ≤ s.max' hn + 1 := by omega
    have hCardReal : (s.card : ℝ) + (s.min' hn : ℝ) ≤ (s.max' hn : ℝ) + 1 := by
      exact_mod_cast hCardAdd
    have hLo := (hs (s.min' hn) (s.min'_mem hn)).2
    have hHi := (hs (s.max' hn) (s.max'_mem hn)).1
    rw [← sub_le_iff_le_add, le_div_iff₀ hL]
    have hMul := mul_le_mul_of_nonneg_left hCardReal hL.le
    nlinarith only [hMul, hLo, hHi]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty, Nat.cast_zero]
    exact add_nonneg (div_nonneg (by linarith only [hpq, hd]) hL.le) (by norm_num)

noncomputable def gridCellsNearIntervals (N : ℕ) (a L d : ℝ) (S : Finset (ℝ × ℝ)) :
    Finset (Fin N) := by
  classical
  exact univ.filter (fun i => ∃ p ∈ S,
    realIntervalCellLeft a L i.val ≤ p.2 + d ∧ p.1 - d ≤ realIntervalCellLeft a L i.val + L)

theorem mem_gridCellsNearIntervals {N : ℕ} {a L d : ℝ} {S : Finset (ℝ × ℝ)} {i : Fin N} :
    i ∈ gridCellsNearIntervals N a L d S ↔ ∃ p ∈ S,
      realIntervalCellLeft a L i.val ≤ p.2 + d ∧ p.1 - d ≤ realIntervalCellLeft a L i.val + L := by
  classical
  simp only [gridCellsNearIntervals, Finset.mem_filter, Finset.mem_univ, true_and]

theorem gridCellsNearIntervals_card_le {N : ℕ} {a L d W : ℝ} (hL : 0 < L) (hd : 0 ≤ d)
    (S : Finset (ℝ × ℝ)) (hS : ∀ p ∈ S, p.1 ≤ p.2 ∧ p.2 - p.1 ≤ W) :
    ((gridCellsNearIntervals N a L d S).card : ℝ) ≤
      (S.card : ℝ) * ((W + 2 * d) / L + 2) := by
  classical
  let F (p : ℝ × ℝ) : Finset (Fin N) := univ.filter (fun i =>
    realIntervalCellLeft a L i.val ≤ p.2 + d ∧ p.1 - d ≤ realIntervalCellLeft a L i.val + L)
  have hUnion : gridCellsNearIntervals N a L d S = S.biUnion F := by
    ext i
    simp only [mem_gridCellsNearIntervals, Finset.mem_biUnion, F,
      Finset.mem_filter, Finset.mem_univ, true_and]
  have hOne (p : ℝ × ℝ) (hp : p ∈ S) :
      ((F p).card : ℝ) ≤ (W + 2 * d) / L + 2 := by
    let J : Finset ℕ := (F p).image Fin.val
    have hCard : J.card = (F p).card := Finset.card_image_of_injective _ Fin.val_injective
    have hBounds : ∀ j ∈ J, a + L * (j : ℝ) ≤ p.2 + d ∧ p.1 - d ≤ a + L * (j : ℝ) + L := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact (Finset.mem_filter.mp hi).2
    have h := real_grid_cell_indices_card_le hL hd (hS p hp).1 J hBounds
    rw [hCard] at h
    exact h.trans (add_le_add (div_le_div_of_nonneg_right
      (add_le_add (hS p hp).2 (le_refl (2 * d))) hL.le) (le_refl 2))
  rw [hUnion]
  calc
    _ ≤ ∑ p ∈ S, ((F p).card : ℝ) := by exact_mod_cast (Finset.card_biUnion_le (s := S) (t := F))
    _ ≤ ∑ _p ∈ S, ((W + 2 * d) / L + 2) := sum_le_sum (fun p hp => hOne p hp)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

theorem cell_meeting_expanded_interval_mem_grid {N : ℕ} {a L d : ℝ} {S : Finset (ℝ × ℝ)}
    {i : Fin N} {p : ℝ × ℝ} {t : ℝ} (hp : p ∈ S)
    (ht : t ∈ Icc (realIntervalCellLeft a L i.val) (realIntervalCellLeft a L i.val + L))
    (htp : t ∈ Icc (p.1 - d) (p.2 + d)) : i ∈ gridCellsNearIntervals N a L d S := by
  exact mem_gridCellsNearIntervals.mpr ⟨p, hp, ht.1.trans htp.2, htp.1.trans ht.2⟩

end KacFiniteMomentLimitSet
