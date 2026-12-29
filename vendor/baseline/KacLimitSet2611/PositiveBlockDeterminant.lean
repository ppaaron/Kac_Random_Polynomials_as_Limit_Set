import KacLimitSet2611.PositiveDeterminantBound

/-! The positive definite determinant is bounded by the product of
the determinants of its diagonal blocks. -/
open Matrix
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator

namespace KacLimitSet2611

private theorem posSemidef_det_le_prod_diag_fintype {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) : A.det ≤ ∏ i, A i i := by
  let e := (Fintype.equivFin ι).symm
  have h := posSemidef_det_le_prod_diagonal (Fintype.card ι)
    (A.submatrix e e) (hA.submatrix e)
  rw [det_submatrix_equiv_self e] at h
  change A.det ≤ ∏ i, A (e i) (e i) at h
  rwa [e.prod_comp (fun i => A i i)] at h

private theorem exists_pd_normalizer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) : ∃ P : Matrix ι ι ℝ, P.transpose*A*P = 1 := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.posSemidef.nonneg
  rw [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] at hB
  have hu : IsUnit B.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hn
    have hpos := hA.det_pos
    rw [hB,det_mul,det_transpose,hn,mul_zero] at hpos
    exact (lt_irrefl _) hpos
  refine ⟨B⁻¹,?_⟩
  calc
    _ = (B*B⁻¹).transpose*(B*B⁻¹) := by
      rw [hB,transpose_mul]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [mul_nonsing_inv _ hu,transpose_one,one_mul]

private theorem restrict_mul_blockDiagonal {ι β κ : Type*} [Fintype ι] [Fintype β] [DecidableEq β]
    (A : Matrix κ (ι × β) ℝ) (P : β → Matrix ι ι ℝ) (b : β) :
    (A*blockDiagonal P).submatrix id (fun i => (i,b)) =
      A.submatrix id (fun i => (i,b))*P b := by
  ext i j
  simp [Matrix.submatrix_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.blockDiagonal,
    mul_ite,Finset.sum_ite_eq']

private theorem restrict_blockDiagonal_transpose_mul
    {ι β κ : Type*} [Fintype ι] [Fintype β] [DecidableEq β]
    (A : Matrix (ι × β) κ ℝ) (P : β → Matrix ι ι ℝ) (b : β) :
    ((blockDiagonal P).transpose*A).submatrix (fun i => (i,b)) id =
      (P b).transpose*A.submatrix (fun i => (i,b)) id := by
  have he := congrArg Matrix.transpose (restrict_mul_blockDiagonal A.transpose P b)
  simpa only [transpose_submatrix,transpose_mul,transpose_transpose] using he

theorem posDef_det_le_prod_block_det {ι β : Type*} [Fintype ι] [Fintype β]
    [DecidableEq ι] [DecidableEq β] (A : Matrix (ι × β) (ι × β) ℝ) (hA : A.PosDef) :
    A.det ≤ ∏ b : β, (A.submatrix (fun i : ι => (i,b)) (fun i : ι => (i,b))).det := by
  let e (b : β) (i : ι) := (i,b)
  let A₀ (b : β) : Matrix ι ι ℝ := A.submatrix (e b) (e b)
  have hA₀ (b : β) : (A₀ b).PosDef :=
    hA.submatrix (fun _ _ he => congrArg Prod.fst he)
  choose P hP using fun b => exists_pd_normalizer (A₀ b) (hA₀ b)
  let D := blockDiagonal P
  let B := D.transpose*A*D
  have hB : B.PosSemidef := by
    have h := hA.posSemidef.conjTranspose_mul_mul_same D
    simpa only [B,conjTranspose_eq_transpose_of_trivial] using h
  have hb (b : β) : B.submatrix (e b) (e b) = 1 := by
    have h := restrict_mul_blockDiagonal (D.transpose*A) P b
    have hh := congrArg (fun M : Matrix (ι × β) ι ℝ => M.submatrix (e b) id) h
    change B.submatrix (e b) (e b) = (D.transpose*A).submatrix (e b) (e b)*P b at hh
    have h' := restrict_blockDiagonal_transpose_mul A P b
    have hf := congrArg (fun M : Matrix ι (ι × β) ℝ => M.submatrix id (e b)) h'
    change (D.transpose*A).submatrix (e b) (e b) = (P b).transpose*A₀ b at hf
    rw [hh,hf,hP]
  have hdiag (i : ι × β) : B i i = 1 := by
    simpa [e] using congrFun (congrFun (hb i.2) i.1) i.1
  have hdet : B.det ≤ 1 := by
    have h := posSemidef_det_le_prod_diag_fintype B hB
    simpa only [hdiag,Finset.prod_const_one] using h
  have hprod (b : β) : (P b).det*((A₀ b).det*(P b).det) = 1 := by
    have h := congrArg Matrix.det (hP b)
    rw [det_mul,det_mul,det_transpose,det_one] at h
    linarith only [h]
  have he : B.det*(∏ b, (A₀ b).det) = A.det := by
    dsimp only [B,D]
    rw [det_mul,det_mul,det_transpose,det_blockDiagonal]
    calc
      _ = A.det * ((∏ b, (P b).det)*((∏ b, (A₀ b).det)*(∏ b, (P b).det))) := by ring
      _ = _ := by simp only [← Finset.prod_mul_distrib,hprod,Finset.prod_const_one,mul_one]
  rw [← he]
  exact (mul_le_mul_of_nonneg_right hdet (Finset.prod_nonneg (fun b _ => (hA₀ b).det_pos.le))).trans_eq
    (one_mul _)

end KacLimitSet2611
