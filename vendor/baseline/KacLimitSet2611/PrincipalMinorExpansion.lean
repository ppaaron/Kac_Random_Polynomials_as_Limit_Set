import Mathlib

/-! Exact principal-minor expansion of det(I+qA), including empty minors. -/

open Matrix Finset

namespace KacLimitSet2611

theorem det_row_piecewise_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (s : Finset ι) :
    Matrix.det (s.piecewise A (1 : Matrix ι ι ℝ)) = (A.submatrix (fun i : s => i.val) (fun i : s => i.val)).det := by
  classical
  let e := Equiv.Set.sumCompl (s : Set ι)
  rw [← Matrix.det_submatrix_equiv_self e]
  have he : Matrix.submatrix (s.piecewise A (1 : Matrix ι ι ℝ)) e e = Matrix.fromBlocks
      (A.submatrix (fun i : s => i.val) (fun i : s => i.val))
      (A.submatrix (fun i : s => i.val) (fun j : ↥((s : Set ι)ᶜ) => j.val)) 0 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · change (s.piecewise A (1 : Matrix ι ι ℝ)) i.val j.val = A i.val j.val
      simp [Finset.piecewise]
    · change (s.piecewise A (1 : Matrix ι ι ℝ)) i.val j.val = A i.val j.val
      simp [Finset.piecewise]
    · have hij : i.val ≠ j.val := fun h => i.property (h.symm ▸ j.property)
      have hi : i.val ∉ s := i.property
      change (s.piecewise A (1 : Matrix ι ι ℝ)) i.val j.val = 0
      simp [Finset.piecewise, hi, hij]
    · change (s.piecewise A (1 : Matrix ι ι ℝ)) i.val j.val =
        (1 : Matrix ↥((s : Set ι)ᶜ) ↥((s : Set ι)ᶜ) ℝ) i j
      have hi : i.val ∉ s := i.property
      simp [Finset.piecewise, hi, Matrix.one_apply, Subtype.ext_iff]
  rw [he, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

theorem det_one_add_eq_sum_principal_minors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    (1+A).det = ∑ s : Finset ι, (A.submatrix (fun i : s => i.val) (fun i : s => i.val)).det := by
  have hh := (Matrix.detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ).map_add_univ A (1 : Matrix ι ι ℝ)
  change (A+1).det = ∑ s : Finset ι, Matrix.det (s.piecewise A (1 : Matrix ι ι ℝ)) at hh
  simpa only [add_comm A 1, det_row_piecewise_identity] using hh

theorem det_one_add_smul_eq_sum_principal_minors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (q : ℝ) :
    (1+q • A).det = ∑ s : Finset ι,
      q^s.card*(A.submatrix (fun i : s => i.val) (fun i : s => i.val)).det := by
  rw [det_one_add_eq_sum_principal_minors]
  apply sum_congr rfl
  intro s _
  simp [Matrix.submatrix_smul]

end KacLimitSet2611
