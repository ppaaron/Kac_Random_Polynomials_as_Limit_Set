import KacLimitSet2611.SimpleZeroSign
import KacLimitSet2611.KacReciprocalTransfer

set_option autoImplicit false

open Polynomial Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem realRootCount_ge_strict_sign_grid (P : ℝ[X]) (x : ℕ → ℝ) (hx : Monotone x) (N : ℕ) :
    (∑ j ∈ range N, if P.eval (x j) * P.eval (x (j + 1)) < 0 then (1 : ℕ) else 0) ≤
      realRootCount P (Icc (x 0) (x N)) := by
  classical
  by_cases hP : P = 0
  · simp [hP, realRootCount_zero]
  let S := (range N).filter (fun j => P.eval (x j) * P.eval (x (j + 1)) < 0)
  have hSCard : S.card = ∑ j ∈ range N, if P.eval (x j) * P.eval (x (j + 1)) < 0 then (1 : ℕ) else 0 := by
    simp only [S, card_eq_sum_ones, sum_filter]
  have hEach (j : S) : ∃ r : ℝ, r ∈ Ioo (x j.val) (x (j.val + 1)) ∧ P.eval r = 0 := by
    have hProd := (mem_filter.mp j.property).2
    obtain ⟨r, hr, hZero⟩ := exists_zero_Icc_of_endpoint_mul_neg (hx (Nat.le_succ j.val)) P.continuous.continuousOn hProd
    refine ⟨r, ⟨?_, ?_⟩, hZero⟩
    · apply lt_of_le_of_ne hr.1
      intro hEq
      have hEnd : P.eval (x j.val) = 0 := hEq.symm ▸ hZero
      rw [hEnd, zero_mul] at hProd
      exact lt_irrefl _ hProd
    · apply lt_of_le_of_ne hr.2
      intro hEq
      have hEnd : P.eval (x (j.val + 1)) = 0 := hEq ▸ hZero
      rw [hEnd, mul_zero] at hProd
      exact lt_irrefl _ hProd
  choose r hr hZero using hEach
  let Z := {y : ℝ | y ∈ Icc (x 0) (x N) ∧ P.IsRoot y}
  have hZ : Z.Finite := (Polynomial.finite_setOf_isRoot hP).subset (fun _ h => h.2)
  letI : Fintype Z := hZ.fintype
  let f (j : S) : Z := ⟨r j, ⟨⟨(hx (Nat.zero_le _)).trans (hr j).1.le,
    (hr j).2.le.trans (hx (Nat.succ_le_of_lt (mem_range.mp (mem_filter.mp j.property).1)))⟩, hZero j⟩⟩
  have hInjective : Function.Injective f := by
    intro j k hEq
    have hRoots : r j = r k := congrArg Subtype.val hEq
    apply Subtype.ext
    by_contra hNe
    rcases lt_or_gt_of_ne hNe with hlt | hgt
    · have hStep := hx (Nat.succ_le_of_lt hlt)
      have hRight := (hr j).2
      have hLeft := (hr k).1
      linarith only [hStep, hRight, hLeft, hRoots]
    · have hStep := hx (Nat.succ_le_of_lt hgt)
      have hRight := (hr k).2
      have hLeft := (hr j).1
      linarith only [hStep, hRight, hLeft, hRoots]
  have hCard := Fintype.card_le_of_injective f hInjective
  rw [Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hCard
  rw [← hSCard, realRootCount_eq_ncard_isRoot hP]
  exact hCard

end KacSecondMomentLimitSet
