import Mathlib

/-! A block diagonal determinant with a low-rank correction reduces to a
determinant on the index type of the correcting columns. -/

open Matrix

namespace KacLimitSet2611

theorem det_block_diag_add_low_rank {ι κ τ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    (A : Matrix ι ι ℝ) (hA : IsUnit A.det)
    (U₁ : Matrix ι τ ℝ) (U₂ : Matrix κ τ ℝ)
    (V₁ : Matrix τ ι ℝ) (V₂ : Matrix τ κ ℝ) :
    (fromBlocks A 0 0 (1 : Matrix κ κ ℝ) + (fromRows U₁ U₂)*(fromCols V₁ V₂)).det =
      A.det * (1 + V₁*A⁻¹*U₁ + V₂*U₂).det := by
  let F := fromBlocks A 0 0 (1 : Matrix κ κ ℝ)
  let U := fromRows (A⁻¹*U₁) U₂
  let V := fromCols V₁ V₂
  have hF : F*U = fromRows U₁ U₂ := by
    simp [F, U, fromBlocks_mul_fromRows, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA]
  have hM : F+(fromRows U₁ U₂)*V = F*(1+U*V) := by
    rw [Matrix.mul_add, mul_one, ← Matrix.mul_assoc, hF]
  change (F+(fromRows U₁ U₂)*V).det = _
  rw [hM, det_mul, det_one_add_mul_comm]
  have hVU : V*U = V₁*A⁻¹*U₁+V₂*U₂ := by
    simp only [V, U, fromCols_mul_fromRows, Matrix.mul_assoc]
  rw [hVU]
  simp [F, ← add_assoc]

end KacLimitSet2611
