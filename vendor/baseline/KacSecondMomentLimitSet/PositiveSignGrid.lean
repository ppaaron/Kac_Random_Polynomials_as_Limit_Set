import KacLimitSet2611.GaussianSignGrid

set_option autoImplicit false

open Set Finset
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem positive_sign_grid_iff (f : ℕ → ℝ) (N : ℕ)
    (hNonzero : ∀ j ≤ N, f j ≠ 0) :
    (∀ j ≤ N, 0 < f j) ↔
      0 < f 0 ∧ (∑ j ∈ range N, if f j * f (j+1) < 0 then 1 else 0 : ℕ) = 0 := by
  classical
  constructor
  · intro h
    refine ⟨h 0 (Nat.zero_le _), ?_⟩
    apply Finset.sum_eq_zero
    intro j hj
    have hjN : j < N := Finset.mem_range.mp hj
    exact if_neg (not_lt.mpr (mul_nonneg (h j (by omega)).le (h (j+1) (by omega)).le))
  · rintro ⟨hFirst, hSum⟩ j hj
    have hAll : ∀ k ≤ N, 0 < f k := by
      intro k
      induction k with
      | zero => exact fun _ => hFirst
      | succ k ih =>
        intro hk
        have hPrev := ih (by omega)
        have hTerm : (if f k * f (k+1) < 0 then 1 else 0 : ℕ) ≤ 0 := by
          calc
            _ ≤ ∑ j ∈ range N, if f j * f (j+1) < 0 then 1 else 0 :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
            _ = 0 := hSum
        have hNoFlip : ¬ f k * f (k+1) < 0 := by
          intro hFlip
          simp only [if_pos hFlip] at hTerm
          omega
        have hNext : 0 ≤ f (k+1) := nonneg_of_mul_nonneg_right (not_lt.mp hNoFlip) hPrev
        exact lt_of_le_of_ne hNext (Ne.symm (hNonzero (k+1) hk))
    exact hAll j hj

end KacSecondMomentLimitSet
