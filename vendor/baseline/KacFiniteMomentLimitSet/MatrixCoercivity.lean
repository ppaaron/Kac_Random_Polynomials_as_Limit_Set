import Mathlib

set_option autoImplicit false

open Matrix Finset
open scoped RealInnerProductSpace

namespace KacFiniteMomentLimitSet

theorem real_hermitian_eigenvalue_lower_of_quadratic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (c : ℝ)
    (hLower : ∀ v : ι → ℝ, c * (∑ i, v i ^ 2) ≤ v ⬝ᵥ (A *ᵥ v)) (i : ι) :
    c ≤ hA.eigenvalues i := by
  let v : EuclideanSpace ℝ ι := hA.eigenvectorBasis i
  have hUnit : ∑ j, v j ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    simp only [v, hA.eigenvectorBasis.orthonormal.norm_eq_one, one_pow]
  have hEig : hA.eigenvalues i = (fun j => v j) ⬝ᵥ (A *ᵥ (fun j => v j)) := by
    simpa only [star_trivial] using hA.eigenvalues_eq i
  have h := hLower (fun j => v j)
  rw [hUnit, mul_one, ← hEig] at h
  exact h

theorem real_hermitian_determinant_lower_of_quadratic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (hLower : ∀ v : ι → ℝ, c * (∑ i, v i ^ 2) ≤ v ⬝ᵥ (A *ᵥ v)) :
    c ^ Fintype.card ι ≤ A.det := by
  calc
    _ = ∏ _i : ι, c := by simp only [prod_const, card_univ]
    _ ≤ ∏ i, hA.eigenvalues i := prod_le_prod (fun _ _ => hc)
      (fun i _ => real_hermitian_eigenvalue_lower_of_quadratic hA c hLower i)
    _ = _ := hA.det_eq_prod_eigenvalues.symm

theorem real_matrix_posDef_of_quadratic_lower {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hLower : ∀ v : ι → ℝ, c * (∑ i, v i ^ 2) ≤ v ⬝ᵥ (A *ᵥ v)) : A.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hA
  intro v hv
  have hNonzero : ∃ i, v i ≠ 0 := by
    by_contra! hZero
    exact hv (funext hZero)
  obtain ⟨i, hi⟩ := hNonzero
  have hSquare : 0 < ∑ j, v j ^ 2 :=
    sum_pos' (fun j _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩
  simpa only [star_trivial] using (mul_pos hc hSquare).trans_le (hLower v)

end KacFiniteMomentLimitSet
