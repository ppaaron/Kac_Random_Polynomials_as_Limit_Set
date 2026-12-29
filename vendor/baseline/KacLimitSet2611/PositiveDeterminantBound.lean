import Mathlib

/-! Hadamard's determinant bound for arbitrary real positive semidefinite matrices.
The proof includes singular matrices and dimension zero. -/

open Matrix InnerProductSpace
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace KacLimitSet2611

theorem abs_det_le_prod_column_norm (k : ℕ) (B : Matrix (Fin k) (Fin k) ℝ) :
    |B.det| ≤ ∏ i, ‖(WithLp.toLp 2 (fun j => B j i) : EuclideanSpace ℝ (Fin k))‖ := by
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  let v : Fin k → EuclideanSpace ℝ (Fin k) := fun i => WithLp.toLp 2 (fun j => B j i)
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k) := ⟨by simp⟩
  have hh := b.toBasis.orientation.abs_volumeForm_apply_le v
  rw [b.toBasis.orientation.volumeForm_robust' b] at hh
  have he : b.toBasis.det v = B.det := by
    rw [Module.Basis.det_apply]
    congr 1
  simpa only [he] using hh

theorem posSemidef_det_le_prod_diagonal (k : ℕ) (A : Matrix (Fin k) (Fin k) ℝ)
    (hA : A.PosSemidef) : A.det ≤ ∏ i, A i i := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  let v : Fin k → EuclideanSpace ℝ (Fin k) := fun i => WithLp.toLp 2 (fun j => B j i)
  have hcol (i : Fin k) : (star B*B) i i = ‖v i‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Matrix.mul_apply, star_eq_conjTranspose, v, pow_two]
  have hb := abs_det_le_prod_column_norm k B
  have he : (star B*B).det = |B.det|^2 := by
    rw [Matrix.det_mul, star_eq_conjTranspose]
    rw [Matrix.det_conjTranspose, star_trivial, sq_abs, pow_two]
  rw [he]
  simp_rw [hcol]
  rw [Finset.prod_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hb 2

theorem posSemidef_det_bounds_of_diag_le (k : ℕ) (A : Matrix (Fin k) (Fin k) ℝ)
    (hA : A.PosSemidef) (C : ℝ) (hdiag : ∀ i, A i i ≤ C) :
    0 ≤ A.det ∧ A.det ≤ C^k := by
  refine ⟨hA.det_nonneg, (posSemidef_det_le_prod_diagonal k A hA).trans ?_⟩
  calc
    _ ≤ ∏ _ : Fin k, C := Finset.prod_le_prod (fun _ _ => hA.diag_nonneg) (fun i _ => hdiag i)
    _ = _ := by simp

end KacLimitSet2611
