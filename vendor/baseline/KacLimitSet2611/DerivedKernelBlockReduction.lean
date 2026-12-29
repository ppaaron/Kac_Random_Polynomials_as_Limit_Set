import Mathlib

/-! Block determinant identities for the finite difference of a derived kernel.
The integration matrix and its transpose are removed by determinant-one
shears. A second pair of shears isolates the bulk and the endpoint matrices. -/

open Matrix

namespace KacLimitSet2611

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def lowerMatrixShear (A : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks 1 0 A 1

private def upperMatrixShear (A : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks 1 A 0 1

@[simp] private theorem det_lowerMatrixShear (A : Matrix ι ι ℝ) :
    (lowerMatrixShear A).det = 1 := by
  simp [lowerMatrixShear]

@[simp] private theorem det_upperMatrixShear (A : Matrix ι ι ℝ) :
    (upperMatrixShear A).det = 1 := by
  simp [upperMatrixShear]

theorem derivedKernel_det_reduce_integration (p : ℝ) (U B X Y S : Matrix ι ι ℝ)
    (hS : S = U.transpose - U) :
    (fromBlocks (1-p • (B*U.transpose+X)) (-(p • B))
      (p • (U*B*U.transpose+U*X-Y*U.transpose+S)) (1+p • (U*B-Y))).det =
    (fromBlocks (1-p • X) (-(p • B)) ((p-1) • S) (1-p • Y)).det := by
  let M := fromBlocks (1-p • (B*U.transpose+X)) (-(p • B))
    (p • (U*B*U.transpose+U*X-Y*U.transpose+S)) (1+p • (U*B-Y))
  let M₁ := fromBlocks (1-p • (B*U.transpose+X)) (-(p • B))
    (U+p • (S-Y*U.transpose)) (1-p • Y)
  let M₂ := fromBlocks (1-p • X) (-(p • B)) ((p-1) • S) (1-p • Y)
  have hl : lowerMatrixShear U * M = M₁ := by
    unfold lowerMatrixShear M M₁
    rw [fromBlocks_multiply, fromBlocks_inj]
    refine ⟨by simp, by simp, ?_, ?_⟩
    · simp only [one_mul, mul_one, mul_sub, mul_add, Matrix.mul_smul, Matrix.mul_assoc]
      module
    · simp only [one_mul, mul_neg, Matrix.mul_smul]
      module
  have hr : M₁ * lowerMatrixShear (-U.transpose) = M₂ := by
    unfold M₁ lowerMatrixShear M₂
    rw [fromBlocks_multiply, fromBlocks_inj]
    refine ⟨?_, by simp, ?_, by simp⟩
    · simp only [mul_one, mul_neg, neg_mul, neg_neg, Matrix.smul_mul]
      module
    · simp only [mul_one, mul_neg, sub_mul, one_mul, Matrix.smul_mul]
      calc
        _ = -(U.transpose-U)+p • S := by module
        _ = _ := by rw [← hS]; module
  change M.det = M₂.det
  rw [← hr, ← hl, det_mul, det_mul, det_lowerMatrixShear, det_lowerMatrixShear, one_mul, mul_one]

theorem derivedKernel_det_isolate_endpoints (p : ℝ) (B X Y Q : Matrix ι ι ℝ) :
    (fromBlocks (1-p • X) (-(p • B)) Q (1-p • Y)).det =
    (fromBlocks (1-p • X+p • (B*Q)+p^2 • (B*Y*Q)) (-(p^2 • (B*Y)))
      (p • (Y*Q)) (1-p • Y)).det := by
  let M := fromBlocks (1-p • X) (-(p • B)) Q (1-p • Y)
  let M₁ := fromBlocks (1-p • X+p • (B*Q)) (-(p^2 • (B*Y))) Q (1-p • Y)
  let M₂ := fromBlocks (1-p • X+p • (B*Q)+p^2 • (B*Y*Q)) (-(p^2 • (B*Y)))
    (p • (Y*Q)) (1-p • Y)
  have hl : upperMatrixShear (p • B) * M = M₁ := by
    unfold upperMatrixShear M M₁
    rw [fromBlocks_multiply, fromBlocks_inj]
    refine ⟨by simp, ?_, by simp, by simp⟩
    simp only [one_mul, mul_sub, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    module
  have hr : M₁ * lowerMatrixShear (-Q) = M₂ := by
    unfold M₁ lowerMatrixShear M₂
    rw [fromBlocks_multiply, fromBlocks_inj]
    refine ⟨by simp, by simp, ?_, by simp⟩
    simp only [mul_one, mul_neg, sub_mul, one_mul, Matrix.smul_mul]
    module
  change M.det = M₂.det
  rw [← hr, ← hl, det_mul, det_mul, det_upperMatrixShear, det_lowerMatrixShear, one_mul, mul_one]

theorem derivedKernel_det_of_primitive {ν : Type*} [Fintype ν]
    (p : ℝ) (D P C : Matrix ι ν ℝ) (H : Matrix ν ν ℝ) (U S : Matrix ι ι ℝ)
    (hP : P = U*D+C) (hS : S = U.transpose-U) (hC : C*H*C.transpose = 0) :
    (fromBlocks (1-p • (D*H*P.transpose)) (-(p • (D*H*D.transpose)))
      (p • (P*H*P.transpose+S)) (1+p • (P*H*D.transpose))).det =
    (fromBlocks (1-p • (D*H*C.transpose)) (-(p • (D*H*D.transpose)))
      ((p-1) • S) (1+p • (C*H*D.transpose))).det := by
  let B := D*H*D.transpose
  let X := D*H*C.transpose
  let Y := -(C*H*D.transpose)
  have hDP : D*H*P.transpose = B*U.transpose+X := by
    rw [hP, transpose_add, transpose_mul, Matrix.mul_add]
    simp only [B, X, Matrix.mul_assoc]
  have hPD : P*H*D.transpose = U*B-Y := by
    rw [hP, Matrix.add_mul, Matrix.add_mul]
    simp only [B, Y, sub_neg_eq_add, Matrix.mul_assoc]
  have hPP : P*H*P.transpose = U*B*U.transpose+U*X-Y*U.transpose := by
    rw [hP, transpose_add, transpose_mul, Matrix.add_mul, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add, hC, add_zero]
    simp only [B, X, Y, neg_mul, sub_neg_eq_add, Matrix.mul_assoc]
  rw [hDP, hPD, hPP,
    show D*H*D.transpose = B from rfl, derivedKernel_det_reduce_integration _ _ _ _ _ _ hS]
  simp only [B, X, Y, smul_neg, sub_neg_eq_add]

end KacLimitSet2611
