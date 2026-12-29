import KacLimitSet2611.MatrixPfaffian

/-! Laplace expansion and continuity on families of skew matrices. -/

open Fin
open scoped BigOperators

namespace KacLimitSet2611

theorem matrix_submatrix_skew {ι κ : Type*} {A : Matrix ι ι ℝ}
    (hA : A.transpose = -A) (f : κ → ι) :
    (A.submatrix f f).transpose = -(A.submatrix f f) := by
  ext i j
  exact congrFun (congrFun hA (f i)) (f j)

theorem matrix_congruence_skew {ι κ : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.transpose = -A) (P : Matrix κ ι ℝ) :
    (P*A*P.transpose).transpose = -(P*A*P.transpose) := by
  simp [Matrix.transpose_mul, hA, Matrix.mul_assoc]

theorem matrixPfaffian_zero (A : Matrix (Fin (2*0)) (Fin (2*0)) ℝ) :
    matrixPfaffian A = 1 := rfl

def pfaffianMinorIndex {k : ℕ} (i : Fin (2*k+1)) (j : Fin (2*k)) : Fin (2*(k+1)) :=
  (i.succAbove j).succ

theorem matrixPfaffian_laplace {k : ℕ} (A : Matrix (Fin (2*(k+1))) (Fin (2*(k+1))) ℝ)
    (hA : A.transpose = -A) :
    matrixPfaffian A = ∑ i : Fin (2*k+1), (-1 : ℝ)^i.val * A 0 i.succ *
      matrixPfaffian (A.submatrix (pfaffianMinorIndex i) (pfaffianMinorIndex i)) := by
  let e := Pi.basisFun ℝ (Fin (2*(k+1)))
  have he : Matrix.vecCons (e 0) (Fin.tail e) = e := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]
  change pfaffianForm A.toBilin' (k+1) e = _
  conv_lhs => rw [← he, pfaffianForm_vecCons _ (matrix_toBilin_diag_eq_zero_of_skew A hA)]
  apply Finset.sum_congr rfl
  intro i _
  have hb : A.toBilin' (e 0) (Fin.tail e i) = A 0 i.succ := by
    simp only [e, Fin.tail, Pi.basisFun_apply, Matrix.toBilin'_single]
  rw [hb]
  congr 1
  let U := A.submatrix (pfaffianMinorIndex i) (pfaffianMinorIndex i)
  change _ = pfaffianForm U.toBilin' k (Pi.basisFun ℝ (Fin (2*k)))
  apply pfaffianForm_congr_of_entries _ _ (matrix_toBilin_diag_eq_zero_of_skew _ hA)
    (matrix_toBilin_diag_eq_zero_of_skew _ (matrix_submatrix_skew hA _))
  intro j l
  simp only [e, Fin.removeNth_apply, Fin.tail, Pi.basisFun_apply, Matrix.toBilin'_single]
  rfl

theorem continuous_matrixPfaffian_of_skew {X : Type*} [TopologicalSpace X] {k : ℕ}
    (A : X → Matrix (Fin (2*k)) (Fin (2*k)) ℝ)
    (hA : ∀ x, (A x).transpose = -(A x)) (hc : ∀ i j, Continuous (fun x => A x i j)) :
    Continuous (fun x => matrixPfaffian (A x)) := by
  induction k with
  | zero => simp only [matrixPfaffian_zero]; exact continuous_const
  | succ k ih =>
      simp_rw [fun x => matrixPfaffian_laplace (A x) (hA x)]
      apply continuous_finset_sum _ (fun i _ => ?_)
      exact (continuous_const.mul (hc 0 i.succ)).mul
        (ih (fun x => (A x).submatrix (pfaffianMinorIndex i) (pfaffianMinorIndex i))
          (fun x => matrix_submatrix_skew (hA x) _) (fun _ _ => hc _ _))

theorem matrixPfaffian_smul {k : ℕ} (A : Matrix (Fin (2*k)) (Fin (2*k)) ℝ)
    (hA : A.transpose = -A) (c : ℝ) :
    matrixPfaffian (c • A) = c^k * matrixPfaffian A := by
  induction k with
  | zero => simp only [matrixPfaffian_zero, pow_zero, one_mul]
  | succ k ih =>
      have hs : (c • A).transpose = -(c • A) := by
        rw [Matrix.transpose_smul, hA, smul_neg]
      rw [matrixPfaffian_laplace _ hs, matrixPfaffian_laplace A hA, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hm : (c • A).submatrix (pfaffianMinorIndex i) (pfaffianMinorIndex i) =
          c • A.submatrix (pfaffianMinorIndex i) (pfaffianMinorIndex i) := rfl
      rw [hm, ih _ (matrix_submatrix_skew hA _), pow_succ]
      simp only [Matrix.smul_apply, smul_eq_mul]
      ring

end KacLimitSet2611
