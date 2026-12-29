import Mathlib

set_option autoImplicit false

/-! Finite-rank core of Appendix B.15. The analytic envelope and geometric
sampling estimates are separate from this exact rank obstruction. -/

open Matrix
open scoped BigOperators Matrix

namespace KacFiniteMomentLimitSet

noncomputable def exponentialSum {k : ℕ} (a t : Fin k → ℝ) (x : ℝ) : ℝ :=
  ∑ ℓ, a ℓ * Real.exp (-t ℓ * x)

noncomputable def exponentialLeft {k n : ℕ} (a t : Fin k → ℝ) (x w : Fin n → ℝ) :
    Matrix (Fin n) (Fin k) ℝ := fun i ℓ => w i * a ℓ * Real.exp (-t ℓ * x i)

noncomputable def exponentialRight {k n : ℕ} (t : Fin k → ℝ) (x w : Fin n → ℝ) :
    Matrix (Fin k) (Fin n) ℝ := fun ℓ j => w j * Real.exp (-t ℓ * x j)

theorem exponential_sum_matrix_factorization {k n : ℕ}
    (a t : Fin k → ℝ) (x w : Fin n → ℝ) :
    (fun i j => w i * w j * exponentialSum a t (x i + x j)) =
      exponentialLeft a t x w * exponentialRight t x w := by
  ext i j
  simp only [Matrix.mul_apply, exponentialSum, exponentialLeft, exponentialRight, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ℓ _
  rw [mul_add, Real.exp_add]
  ring

theorem exponential_sum_matrix_rank_le {k n : ℕ}
    (a t : Fin k → ℝ) (x w : Fin n → ℝ) :
    Matrix.rank (fun i j => w i * w j * exponentialSum a t (x i + x j)) ≤ k := by
  rw [exponential_sum_matrix_factorization]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

theorem exponential_sum_matrix_not_strictly_dominant {k : ℕ}
    (a t : Fin k → ℝ) (x w : Fin (k + 1) → ℝ) :
    ¬ (∀ i, (∑ j ∈ Finset.univ.erase i,
          |w i * w j * exponentialSum a t (x i + x j)|) <
        |w i * w i * exponentialSum a t (x i + x i)|) := by
  intro hdom
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    fun i j => w i * w j * exponentialSum a t (x i + x j)
  have hdet : M.det ≠ 0 := det_ne_zero_of_sum_row_lt_diag (by
    simpa only [Real.norm_eq_abs] using hdom)
  have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hr := Matrix.rank_of_isUnit M hunit
  have hle := exponential_sum_matrix_rank_le a t x w
  change M.rank ≤ k at hle
  rw [Fintype.card_fin] at hr
  omega

end KacFiniteMomentLimitSet
