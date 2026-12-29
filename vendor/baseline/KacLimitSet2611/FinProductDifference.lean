import Mathlib

/-! Telescoping a finite product difference along the ordered indices. -/

open scoped BigOperators

namespace KacLimitSet2611

theorem prod_fin_sub_prod_eq_sum {n : ℕ} (f g : Fin n → ℝ) :
    (∏ i, f i) - (∏ i, g i) =
      ∑ i, (f i-g i) * ∏ j, (if j = i then 1 else if j < i then f j else g j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : (∏ j : Fin (n+1), if j = 0 then (1:ℝ) else if j < 0 then f j else g j) =
        ∏ j : Fin n, g j.succ := by
      rw [Fin.prod_univ_succ]
      simp
    have hs (i : Fin n) :
        (∏ j : Fin (n+1), if j = i.succ then (1:ℝ) else if j < i.succ then f j else g j) =
          f 0 * ∏ j : Fin n, (if j = i then 1 else if j < i then f j.succ else g j.succ) := by
      rw [Fin.prod_univ_succ]
      have hne : (0 : Fin (n+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
      simp [hne]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ, h0]
    simp_rw [hs, mul_left_comm _ (f 0), ← Finset.mul_sum]
    rw [← ih (fun j => f j.succ) (fun j => g j.succ)]
    ring

theorem prod_fin_skip_eq_subtype {n : ℕ} (i : Fin n) (f : Fin n → ℝ) :
    (∏ j, if j = i then (1:ℝ) else f j) = ∏ j : {j : Fin n // j ≠ i}, f j := by
  classical
  have he (j : Fin n) : (if j = i then (1:ℝ) else f j) = if j ≠ i then f j else 1 := by
    by_cases hj : j = i <;> simp [hj]
  simp_rw [he]
  rw [← Finset.prod_filter]
  exact Finset.prod_subtype _ (by simp) f

end KacLimitSet2611
