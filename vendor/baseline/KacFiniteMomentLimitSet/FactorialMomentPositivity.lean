import Mathlib

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem choose_gram_sum (N i j : ℕ) (hj : j < N) :
    (∑ l ∈ range N, i.choose l * j.choose l) = (i + j).choose j := by
  calc
    _ = ∑ l ∈ range (j + 1), i.choose l * j.choose l := by
      symm
      apply sum_subset (range_mono (Nat.succ_le_of_lt hj))
      intro l hl hNot
      have hlt : j < l := by have h := not_lt.mp (fun h => hNot (mem_range.mpr h)); omega
      rw [Nat.choose_eq_zero_of_lt hlt, mul_zero]
    _ = _ := by
      symm
      rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply sum_congr rfl
      intro l hl
      rw [Nat.choose_symm (Nat.le_of_lt_succ (mem_range.mp hl))]

theorem factorial_gram_entry (N : ℕ) (i j : Fin N) :
    ((i.val + j.val).factorial : ℝ) =
      ∑ l : Fin N, ((i.val.factorial : ℝ) * (i.val.choose l.val : ℝ)) *
        ((j.val.factorial : ℝ) * (j.val.choose l.val : ℝ)) := by
  have hNat : (∑ l ∈ range N, i.val.factorial * i.val.choose l * (j.val.factorial * j.val.choose l)) =
      (i.val + j.val).factorial := by
    calc
      _ = i.val.factorial * j.val.factorial * (∑ l ∈ range N, i.val.choose l * j.val.choose l) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro l _
        ring
      _ = i.val.factorial * j.val.factorial * (i.val + j.val).choose j.val := by rw [choose_gram_sum N i.val j.val j.isLt]
      _ = _ := by
        have h := Nat.add_choose_mul_factorial_mul_factorial i.val j.val
        nlinarith only [h]
  rw [Fin.sum_univ_eq_sum_range (fun l : ℕ => ((i.val.factorial : ℝ) * (i.val.choose l : ℝ)) *
    ((j.val.factorial : ℝ) * (j.val.choose l : ℝ))) N]
  exact_mod_cast hNat.symm

theorem factorial_moment_gram_factorization (N : ℕ) (v : Fin N → ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, v i * v j * ((i.val + j.val).factorial : ℝ)) =
      ∑ l : Fin N, (∑ i : Fin N, v i * (i.val.factorial : ℝ) * (i.val.choose l.val : ℝ)) ^ 2 := by
  let L (i l : Fin N) : ℝ := (i.val.factorial : ℝ) * (i.val.choose l.val : ℝ)
  calc
    _ = ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N, v i * v j * (L i l * L j l) := by
      simp_rw [factorial_gram_entry N, mul_sum]
      rfl
    _ = ∑ i : Fin N, ∑ l : Fin N, ∑ j : Fin N, v i * v j * (L i l * L j l) := by
      apply sum_congr rfl
      intro i _
      exact sum_comm
    _ = ∑ l : Fin N, ∑ i : Fin N, ∑ j : Fin N, v i * v j * (L i l * L j l) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro l _
      rw [pow_two, sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      dsimp only [L]
      ring

set_option maxHeartbeats 600000 in
theorem factorial_moment_strict_positive (N : ℕ) (v : Fin N → ℝ) (hv : v ≠ 0) :
    0 < ∑ i : Fin N, ∑ j : Fin N, v i * v j * ((i.val + j.val).factorial : ℝ) := by
  classical
  let J : Finset (Fin N) := univ.filter (fun i => v i ≠ 0)
  have hNonempty : J.Nonempty := by
    have hExists : ∃ i, v i ≠ 0 := by
      by_contra! h
      apply hv
      funext i
      exact h i
    obtain ⟨i, hi⟩ := hExists
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let j := J.max' hNonempty
  have hj : v j ≠ 0 := (mem_filter.mp (max'_mem J hNonempty)).2
  have hGreater (i : Fin N) (hji : j < i) : v i = 0 := by
    by_contra hi
    have hMem : i ∈ J := mem_filter.mpr ⟨mem_univ _, hi⟩
    have hLe : i ≤ j := le_max' J i hMem
    exact (not_le_of_gt hji) hLe
  have hErase : (∑ i ∈ univ.erase j, v i * (i.val.factorial : ℝ) * (i.val.choose j.val : ℝ)) = 0 := by
    apply sum_eq_zero
    intro i hi
    rcases lt_or_gt_of_ne (mem_erase.mp hi).1 with hij | hji
    · rw [Nat.choose_eq_zero_of_lt hij, Nat.cast_zero, mul_zero]
    · rw [hGreater i hji, zero_mul, zero_mul]
  have hSum : (∑ i : Fin N, v i * (i.val.factorial : ℝ) * (i.val.choose j.val : ℝ)) =
      v j * (j.val.factorial : ℝ) := by
    rw [← add_sum_erase univ (fun i : Fin N => v i * (i.val.factorial : ℝ) * (i.val.choose j.val : ℝ)) (mem_univ j),
      hErase, Nat.choose_self, Nat.cast_one, mul_one, add_zero]
  rw [factorial_moment_gram_factorization]
  apply sum_pos' (fun _ _ => sq_nonneg _)
  refine ⟨j, mem_univ _, ?_⟩
  rw [hSum]
  exact sq_pos_of_ne_zero (mul_ne_zero hj (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

end KacFiniteMomentLimitSet
