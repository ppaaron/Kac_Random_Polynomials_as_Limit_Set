import KacLimitSet2611.AlternatingPfaffian

/-! Matrix Pfaffians through the alternating form and the change-of-basis law. -/

open Fin
open scoped BigOperators Matrix

namespace KacLimitSet2611

theorem pfaffianForm_congr_of_entries {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (C : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (hB : ∀ x, B x x = 0) (hC : ∀ y, C y y = 0) (k : ℕ)
    (v : Fin (2*k) → V) (w : Fin (2*k) → W)
    (h : ∀ i j, B (v i) (v j) = C (w i) (w j)) :
    pfaffianForm B k v = pfaffianForm C k w := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hv : Matrix.vecCons (v 0) (Fin.tail v) = v := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]
      have hw : Matrix.vecCons (w 0) (Fin.tail w) = w := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]
      conv_lhs => rw [← hv, pfaffianForm_vecCons _ hB]
      conv_rhs => rw [← hw, pfaffianForm_vecCons _ hC]
      apply Finset.sum_congr rfl
      intro i _
      rw [show B (v 0) (Fin.tail v i) = C (w 0) (Fin.tail w i) from h 0 i.succ]
      congr 1
      exact ih _ _ (fun j l => h (i.succAbove j).succ (i.succAbove l).succ)

theorem matrix_toBilin_diag_eq_zero_of_skew {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.transpose = -A) (x : ι → ℝ) :
    A.toBilin' x x = 0 := by
  have h (i j : ι) : A j i = -A i j := congrFun (congrFun hA i) j
  rw [Matrix.toBilin'_apply]
  have hs : (∑ i, ∑ j, x i * A i j * x j) = -(∑ i, ∑ j, x i * A i j * x j) := by
    calc
      _ = ∑ i, ∑ j, x j * A j i * x i := Finset.sum_comm
      _ = _ := by
        simp only [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [h i j]
        ring
  linarith

noncomputable def matrixPfaffian {k : ℕ} (A : Matrix (Fin (2*k)) (Fin (2*k)) ℝ) : ℝ :=
    pfaffianForm A.toBilin' k (Pi.basisFun ℝ (Fin (2*k)))

theorem matrixPfaffian_congruence {k : ℕ} (A P : Matrix (Fin (2*k)) (Fin (2*k)) ℝ)
    (hA : A.transpose = -A) :
    matrixPfaffian (P*A*P.transpose) = P.det * matrixPfaffian A := by
  let e := Pi.basisFun ℝ (Fin (2*k))
  have hSkew : (P*A*P.transpose).transpose = -(P*A*P.transpose) := by
    simp [Matrix.transpose_mul, hA, Matrix.mul_assoc]
  have he (i j : Fin (2*k)) : (P*A*P.transpose).toBilin' (e i) (e j) =
      A.toBilin' (P i) (P j) := by
    have hb : (P*A*P.transpose).toBilin' (e i) (e j) = (P*A*P.transpose) i j := by
      simpa only [e, Pi.basisFun_apply] using Matrix.toBilin'_single (P*A*P.transpose) i j
    rw [hb, Matrix.toBilin'_apply]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have h := pfaffianForm_congr_of_entries _ _
    (matrix_toBilin_diag_eq_zero_of_skew _ hSkew) (matrix_toBilin_diag_eq_zero_of_skew _ hA)
    k e (fun i => P i) he
  change matrixPfaffian (P*A*P.transpose) = _ at h
  rw [h]
  have h' := congrArg (fun f : (Fin (2*k) → ℝ) [⋀^Fin (2*k)]→ₗ[ℝ] ℝ => f (fun i => P i))
    ((pfaffianForm A.toBilin' k).eq_smul_basis_det e)
  simp only [AlternatingMap.smul_apply, smul_eq_mul] at h'
  calc
    _ = _ := h'
    _ = matrixPfaffian A * P.det :=
      congrArg (fun x => matrixPfaffian A * x) (Pi.basisFun_det_apply P)
    _ = _ := mul_comm _ _

end KacLimitSet2611
