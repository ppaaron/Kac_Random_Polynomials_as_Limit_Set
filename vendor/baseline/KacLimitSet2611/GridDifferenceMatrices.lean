import Mathlib

/-! Difference, endpoint averaging and integration on consecutive cells.
These identities implement summation by parts including the two endpoints. -/

open Fin Matrix
open scoped BigOperators Matrix

namespace KacLimitSet2611

def cellDifferenceMatrix (N : ℕ) : Matrix (Fin N) (Fin (N+1)) ℝ :=
  Matrix.of fun i j => (if j = i.succ then 1 else 0) - (if j = i.castSucc then 1 else 0)

noncomputable def cellAverageMatrix (N : ℕ) : Matrix (Fin N) (Fin (N+1)) ℝ :=
  Matrix.of fun i j => (if j = i.succ then 1/2 else 0) + (if j = i.castSucc then 1/2 else 0)

noncomputable def cellIntegralMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => (if j < i then 1 else 0) + (if j = i then 1/2 else 0)

def cellLeftEndpointMatrix (N : ℕ) : Matrix (Fin N) (Fin (N+1)) ℝ :=
  Matrix.of fun _ j => if j = 0 then 1 else 0

def cellRightEndpointMatrix (N : ℕ) : Matrix (Fin N) (Fin (N+1)) ℝ :=
  Matrix.of fun _ j => if j = Fin.last N then 1 else 0

noncomputable def cellSignMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (cellIntegralMatrix N).transpose - cellIntegralMatrix N

theorem cellDifferenceMatrix_mulVec (N : ℕ) (x : Fin (N+1) → ℝ) (i : Fin N) :
    (cellDifferenceMatrix N *ᵥ x) i = x i.succ - x i.castSucc := by
  simp [cellDifferenceMatrix, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib,
    ite_mul]

theorem cellAverageMatrix_mulVec (N : ℕ) (x : Fin (N+1) → ℝ) (i : Fin N) :
    (cellAverageMatrix N *ᵥ x) i = (x i.succ + x i.castSucc)/2 := by
  simp [cellAverageMatrix, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib, ite_mul]
  ring

theorem cellIntegralMatrix_mulVec (N : ℕ) (x : Fin N → ℝ) (i : Fin N) :
    (cellIntegralMatrix N *ᵥ x) i = (∑ j ∈ Finset.Iio i, x j) + x i/2 := by
  simp only [cellIntegralMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul,
    Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  have h : (Finset.univ.filter fun j : Fin N => j < i) = Finset.Iio i := by ext; simp
  rw [h]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

private theorem sum_cell_differences_range (N M : ℕ) (h : M ≤ N) (x : Fin (N+1) → ℝ) :
    (∑ j : Fin M, (x (j.castLE h).succ - x (j.castLE h).castSucc)) =
      x ⟨M,by omega⟩ - x 0 := by
  let f (j : ℕ) := x ⟨j%(N+1), Nat.mod_lt _ (by omega)⟩
  have hs := Finset.sum_range_sub f M
  rw [← Fin.sum_univ_eq_sum_range] at hs
  calc
    _ = ∑ j : Fin M, (f (j.val+1)-f j.val) := by
      apply Finset.sum_congr rfl
      intro j _
      have hj := j.isLt
      simp only [f, Nat.mod_eq_of_lt (show j.val+1 < N+1 by omega),
        Nat.mod_eq_of_lt (show j.val < N+1 by omega)]
      rfl
    _ = f M-f 0 := hs
    _ = _ := by
      simp only [f, Nat.mod_eq_of_lt (show M < N+1 by omega), Nat.zero_mod]
      rfl

theorem sum_cell_differences_before (N : ℕ) (x : Fin (N+1) → ℝ) (i : Fin N) :
    (∑ j ∈ Finset.Iio i, (x j.succ - x j.castSucc)) = x i.castSucc - x 0 := by
  have hsum := sum_cell_differences_range N i.val i.isLt.le x
  change (∑ j : Fin i.val, (x (j.castLE i.isLt.le).succ - x (j.castLE i.isLt.le).castSucc)) =
    x i.castSucc - x 0 at hsum
  rw [← hsum]
  apply Finset.sum_bij (fun j hj => (⟨j.val, Fin.lt_def.mp (Finset.mem_Iio.mp hj)⟩ : Fin i.val))
  · simp
  · intro a _ b _ h
    have hv : a.val = b.val := congrArg (fun x : Fin i.val => x.val) h
    exact Fin.eq_of_val_eq hv
  · intro j _
    exact ⟨j.castLE i.isLt.le, Finset.mem_Iio.mpr j.isLt, rfl⟩
  · intros
    rfl

theorem cellAverageMatrix_eq_integral_add_endpoint (N : ℕ) :
    cellAverageMatrix N = cellIntegralMatrix N * cellDifferenceMatrix N + cellLeftEndpointMatrix N := by
  apply Matrix.mulVec_injective
  funext x i
  rw [Matrix.add_mulVec, Pi.add_apply, ← Matrix.mulVec_mulVec, cellAverageMatrix_mulVec,
    cellIntegralMatrix_mulVec]
  simp_rw [cellDifferenceMatrix_mulVec]
  rw [sum_cell_differences_before]
  have he : (cellLeftEndpointMatrix N *ᵥ x) i = x 0 := by
    simp [cellLeftEndpointMatrix, Matrix.mulVec, dotProduct, ite_mul]
  rw [he]
  ring

theorem cellIntegralMatrix_add_transpose (N : ℕ) :
    cellIntegralMatrix N + (cellIntegralMatrix N).transpose = Matrix.of (fun _ _ => (1:ℝ)) := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [cellIntegralMatrix, h, h.asymm, h.ne, h.ne']
  · norm_num [cellIntegralMatrix]
  · simp [cellIntegralMatrix, h, h.asymm, h.ne, h.ne']

theorem cellSignMatrix_apply (N : ℕ) (i j : Fin N) :
    cellSignMatrix N i j = (if i < j then 1 else 0) - (if j < i then 1 else 0) := by
  simp only [cellSignMatrix, cellIntegralMatrix, Matrix.sub_apply, Matrix.transpose_apply,
    Matrix.of_apply, eq_comm]
  ring

private theorem sum_cell_differences (N : ℕ) (x : Fin (N+1) → ℝ) :
    (∑ j : Fin N, (x j.succ - x j.castSucc)) = x (Fin.last N) - x 0 := by
  simpa only [Fin.castLE_refl] using sum_cell_differences_range N N le_rfl x

theorem cellDifferenceMatrix_transpose_mul_ones (N : ℕ) :
    (cellDifferenceMatrix N).transpose * (Matrix.of (fun _ _ : Fin N => (1:ℝ))) =
      (cellRightEndpointMatrix N).transpose - (cellLeftEndpointMatrix N).transpose := by
  ext j i
  let x : Fin (N+1) → ℝ := Pi.single j 1
  have hf (l : Fin N) : cellDifferenceMatrix N l j = x l.succ-x l.castSucc := by
    have h := cellDifferenceMatrix_mulVec N x l
    rw [show x = Pi.single j 1 from rfl, Matrix.mulVec_single_one] at h
    exact h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.sub_apply, mul_one]
  rw [show (∑ l : Fin N, cellDifferenceMatrix N l j) =
      ∑ l : Fin N, (x l.succ-x l.castSucc) from Finset.sum_congr rfl (fun l _ => hf l),
    sum_cell_differences]
  simp [cellLeftEndpointMatrix, cellRightEndpointMatrix, x, Pi.single_apply, eq_comm]

theorem cellDifferenceMatrix_transpose_mul_sign (N : ℕ) :
    (cellDifferenceMatrix N).transpose * cellSignMatrix N =
      (2:ℝ) • (cellAverageMatrix N).transpose -
        (cellLeftEndpointMatrix N).transpose - (cellRightEndpointMatrix N).transpose := by
  let D := cellDifferenceMatrix N
  let U := cellIntegralMatrix N
  let P := cellAverageMatrix N
  let C := cellLeftEndpointMatrix N
  let E := cellRightEndpointMatrix N
  have hP : P.transpose = D.transpose*U.transpose+C.transpose := by
    have ht := congrArg Matrix.transpose (cellAverageMatrix_eq_integral_add_endpoint N)
    simpa only [transpose_add, transpose_mul, D,U,P,C] using ht
  have hU : D.transpose*(U+U.transpose) = E.transpose-C.transpose := by
    change (cellDifferenceMatrix N).transpose * (cellIntegralMatrix N + _) = _
    rw [cellIntegralMatrix_add_transpose, cellDifferenceMatrix_transpose_mul_ones]
  change D.transpose * (U.transpose-U) = (2:ℝ) • P.transpose-C.transpose-E.transpose
  rw [Matrix.mul_sub, hP]
  rw [Matrix.mul_add] at hU
  have hDU : D.transpose*U = E.transpose-C.transpose - D.transpose*U.transpose :=
    eq_sub_of_add_eq hU
  rw [hDU]
  module

end KacLimitSet2611
