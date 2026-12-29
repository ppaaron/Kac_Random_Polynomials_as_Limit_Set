import KacFiniteMomentLimitSet.MatrixCoercivity

set_option autoImplicit false

open Matrix Finset

namespace KacFiniteMomentLimitSet

theorem scalar_identity_quadratic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (v : ι → ℝ) :
    v ⬝ᵥ ((c • (1 : Matrix ι ι ℝ)) *ᵥ v) = c * (∑ i, v i ^ 2) := by
  simp only [smul_mulVec, one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem real_hermitian_principal_quadratic_lower {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {c : ℝ}
    (hLower : ∀ v : ι → ℝ, c * (∑ i, v i ^ 2) ≤ v ⬝ᵥ (A *ᵥ v))
    (e : κ → ι) (he : Function.Injective e) (v : κ → ℝ) :
    c * (∑ i, v i ^ 2) ≤ v ⬝ᵥ (A.submatrix e e *ᵥ v) := by
  have hPSD : (A - c • (1 : Matrix ι ι ℝ)).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hA.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)))
    intro w
    simp only [star_trivial, sub_mulVec, dotProduct_sub, scalar_identity_quadratic]
    exact sub_nonneg.mpr (hLower w)
  have hSub := (hPSD.submatrix e).dotProduct_mulVec_nonneg v
  simp only [submatrix_sub, submatrix_smul, Pi.sub_apply, Pi.smul_apply] at hSub
  rw [submatrix_one e he] at hSub
  simp only [star_trivial, sub_mulVec, dotProduct_sub, scalar_identity_quadratic] at hSub
  exact sub_nonneg.mp hSub

end KacFiniteMomentLimitSet
