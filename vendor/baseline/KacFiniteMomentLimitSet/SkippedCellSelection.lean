import Mathlib

set_option autoImplicit false

open Finset

namespace KacFiniteMomentLimitSet

theorem exists_ordered_cells_avoiding (B : Finset ℕ) (d N : ℕ) (hN : d + B.card ≤ N) :
    ∃ f : Fin d → ℕ, StrictMono f ∧ ∀ j, f j < N ∧ f j ∉ B := by
  classical
  let G := Finset.range N \ B
  have hCard : d ≤ G.card := by
    have h := Finset.card_sdiff_add_card_inter (Finset.range N) B
    have hInter : ((Finset.range N) ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
    rw [Finset.card_range] at h
    dsimp only [G]
    omega
  obtain ⟨S, hSG, hSCard⟩ := Finset.exists_subset_card_eq hCard
  let e := S.orderEmbOfFin hSCard
  refine ⟨e, e.strictMono, ?_⟩
  intro j
  have hj : e j ∈ S := S.orderEmbOfFin_mem hSCard j
  have hG := Finset.mem_sdiff.mp (hSG hj)
  exact ⟨Finset.mem_range.mp hG.1, hG.2⟩

theorem strictMono_fin_nat_gap {d : ℕ} (f : Fin d → ℕ) (hf : StrictMono f)
    (i j : Fin d) (hij : i ≤ j) : f i + (j.val - i.val) ≤ f j := by
  have hAux : ∀ k : ℕ, ∀ hk : k < d, ∀ a : ℕ, ∀ ha : a ≤ k,
      f ⟨a, ha.trans_lt hk⟩ + (k - a) ≤ f ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk a ha
      have hZero : a = 0 := by omega
      subst a
      simp only [Nat.sub_self, Nat.add_zero]
      exact le_rfl
    | succ k ih =>
      intro hk a ha
      by_cases hEq : a = k + 1
      · subst a
        simp only [Nat.sub_self, Nat.add_zero]
        exact le_rfl
      · have hak : a ≤ k := by omega
        have hPrev := ih (by omega) a hak
        have hNext : f ⟨k, by omega⟩ < f ⟨k + 1, hk⟩ := hf (by exact Nat.lt_succ_self k)
        omega
  exact hAux j.val j.isLt i.val (Fin.le_iff_val_le_val.mp hij)

theorem strictMono_fin_nat_real_separation {d : ℕ} (f : Fin d → ℕ) (hf : StrictMono f) (i j : Fin d) :
    |(i.val : ℝ) - (j.val : ℝ)| ≤ |(f i : ℝ) - (f j : ℝ)| := by
  rcases le_total i j with hij | hji
  · have hGap := strictMono_fin_nat_gap f hf i j hij
    have hGapReal : (f i : ℝ) + ((j.val : ℝ) - (i.val : ℝ)) ≤ (f j : ℝ) := by
      have hCast : (f i : ℝ) + (j.val : ℝ) ≤ (f j : ℝ) + (i.val : ℝ) := by
        exact_mod_cast (show f i + j.val ≤ f j + i.val by omega)
      linarith only [hCast]
    have hIndex : (i.val : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr (Fin.le_iff_val_le_val.mp hij)
    have hValues : (f i : ℝ) ≤ (f j : ℝ) := Nat.cast_le.mpr (hf.monotone hij)
    rw [abs_of_nonpos (sub_nonpos.mpr hIndex), abs_of_nonpos (sub_nonpos.mpr hValues)]
    linarith only [hGapReal]
  · have hGap := strictMono_fin_nat_gap f hf j i hji
    have hGapReal : (f j : ℝ) + ((i.val : ℝ) - (j.val : ℝ)) ≤ (f i : ℝ) := by
      have hCast : (f j : ℝ) + (i.val : ℝ) ≤ (f i : ℝ) + (j.val : ℝ) := by
        exact_mod_cast (show f j + i.val ≤ f i + j.val by omega)
      linarith only [hCast]
    have hIndex : (j.val : ℝ) ≤ (i.val : ℝ) := Nat.cast_le.mpr (Fin.le_iff_val_le_val.mp hji)
    have hValues : (f j : ℝ) ≤ (f i : ℝ) := Nat.cast_le.mpr (hf.monotone hji)
    rw [abs_of_nonneg (sub_nonneg.mpr hIndex), abs_of_nonneg (sub_nonneg.mpr hValues)]
    linarith only [hGapReal]

end KacFiniteMomentLimitSet
