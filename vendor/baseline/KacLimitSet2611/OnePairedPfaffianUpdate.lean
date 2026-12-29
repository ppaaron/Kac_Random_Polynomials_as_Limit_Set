import KacLimitSet2611.PairedMatrixPfaffian

/-! Removing an adjacent pair after changing its skew entry. -/

open Matrix

namespace KacLimitSet2611

def pairedSkewEdge {ι : Type*} [DecidableEq ι] (a : ι) : Matrix (ι × Fin 2) (ι × Fin 2) ℝ :=
  Matrix.of fun x y =>
    (if x = (a,0) ∧ y = (a,1) then 1 else 0) -
      (if y = (a,0) ∧ x = (a,1) then 1 else 0)

theorem pairedSkewEdge_skew {ι : Type*} [DecidableEq ι] (a : ι) :
    (pairedSkewEdge a).transpose = -(pairedSkewEdge a) := by
  ext i j
  simp only [pairedSkewEdge, Matrix.of_apply, transpose_apply, neg_apply, neg_sub]

@[simp] theorem pfaffianPairEnumeration_of_pair {ι : Type*} {k : ℕ} (e : Fin k ≃ ι)
    (i : Fin k) (j : Fin 2) :
    pfaffianPairEnumeration e (pfaffianPairEquiv k (i,j)) = (e i,j) := by
  simp [pfaffianPairEnumeration]

@[simp] theorem pfaffianPairEnumeration_first {ι : Type*} {k : ℕ} (e : Fin (k+1) ≃ ι) :
    pfaffianPairEnumeration e 0 = (e 0,0) := by
  have h : pfaffianPairEquiv (k+1) (0,0) = 0 := by
    ext
    simp [pfaffianPairEquiv_val]
  rw [← h, pfaffianPairEnumeration_of_pair]

@[simp] theorem pfaffianPairEnumeration_second {ι : Type*} {k : ℕ} (e : Fin (k+1) ≃ ι) :
    pfaffianPairEnumeration e (0 : Fin (2*k+1)).succ = (e 0,1) := by
  have h : pfaffianPairEquiv (k+1) (0,1) = (0 : Fin (2*k+1)).succ := by
    ext
    rfl
  rw [← h, pfaffianPairEnumeration_of_pair]

noncomputable def pfaffianPairTail {ι : Type*} {k : ℕ} (e : Fin (k+1) ≃ ι) :
    Fin k ≃ {i : ι // i ≠ e 0} :=
  Equiv.ofBijective (fun j => ⟨e j.succ, e.injective.ne (Fin.succ_ne_zero j)⟩) (by
    constructor
    · intro i j hij
      exact Fin.succ_inj.mp (e.injective (congrArg Subtype.val hij))
    · intro i
      obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (fun h : e.symm i.val = 0 =>
        i.property ((e.apply_symm_apply i.val).symm.trans (congrArg e h)))
      have hj' : j.succ = e.symm i.val := hj
      exact ⟨j, Subtype.ext ((congrArg e hj').trans (e.apply_symm_apply i.val))⟩)

theorem pfaffianPairEnumeration_after_head {ι : Type*} {k : ℕ} (e : Fin (k+1) ≃ ι)
    (i : Fin (2*k)) :
    pfaffianPairEnumeration e i.succ.succ =
      ((pfaffianPairEnumeration (pfaffianPairTail e) i).1.val,
        (pfaffianPairEnumeration (pfaffianPairTail e) i).2) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (pfaffianPairEquiv k).surjective i
  have hl : (pfaffianPairEquiv k (a,b)).succ.succ = pfaffianPairEquiv (k+1) (a.succ,b) := by
    ext
    simp only [Fin.val_succ, pfaffianPairEquiv_val]
    omega
  rw [hl, pfaffianPairEnumeration_of_pair, pfaffianPairEnumeration_of_pair]
  rfl

theorem pairedMatrixPfaffianWith_add_first_pair {ι : Type*} [DecidableEq ι] {k : ℕ}
    (e : Fin (k+1) ≃ ι) (A : Matrix (ι × Fin 2) (ι × Fin 2) ℝ) (hA : A.transpose = -A)
    (c : ℝ) :
    pairedMatrixPfaffianWith e (A+c • pairedSkewEdge (e 0)) =
      pairedMatrixPfaffianWith e A + c * pairedMatrixPfaffianWith (pfaffianPairTail e)
        (A.submatrix (fun p : {i : ι // i ≠ e 0} × Fin 2 => (p.1.val,p.2))
          (fun p : {i : ι // i ≠ e 0} × Fin 2 => (p.1.val,p.2))) := by
  let q := pfaffianPairEnumeration e
  let B := A.submatrix q q
  let C := (A+c • pairedSkewEdge (e 0)).submatrix q q
  have hB := matrix_submatrix_skew hA q
  have hC : C.transpose = -C := matrix_submatrix_skew (by
    rw [transpose_add, transpose_smul, hA, pairedSkewEdge_skew, smul_neg, ← neg_add]) q
  have hn (i : Fin (2*k+1)) : q i.succ ≠ (e 0,0) := by
    rw [← pfaffianPairEnumeration_first e]
    exact q.injective.ne (Fin.succ_ne_zero i)
  have hf (i : Fin (2*k+1)) : q i.succ = (e 0,1) ↔ i = 0 := by
    rw [← pfaffianPairEnumeration_second e]
    exact q.injective.eq_iff.trans Fin.succ_inj
  have he (i : Fin (2*k+1)) : C 0 i.succ = B 0 i.succ + if i = 0 then c else 0 := by
    have h01 : (e 0, (0 : Fin 2)) ≠ (e 0, (1 : Fin 2)) := by simp
    change A (q 0) (q i.succ) + c * pairedSkewEdge (e 0) (q 0) (q i.succ) = _
    simp only [B, submatrix_apply, q, pfaffianPairEnumeration_first]
    by_cases hi : i = 0
    · subst i
      have hsecond : pfaffianPairEnumeration e (1 : Fin (2*(k+1))) = (e 0,1) := by
        simpa only [Fin.succ_zero_eq_one] using (pfaffianPairEnumeration_second e)
      simp [pairedSkewEdge, h01, hsecond]
    · have hi' : pfaffianPairEnumeration e i.succ ≠ (e 0,1) := fun hh => hi ((hf i).mp hh)
      simp [pairedSkewEdge, hi, hi', h01]
  have hm (i : Fin (2*k+1)) :
      C.submatrix (pfaffianMinorIndex i) (pfaffianMinorIndex i) =
        B.submatrix (pfaffianMinorIndex i) (pfaffianMinorIndex i) := by
    ext a b
    simp [C, B, pfaffianMinorIndex, pairedSkewEdge, hn]
  have ht := matrixPfaffian_add_pair_of_first_row B C hB hC c he hm
  have htail : matrixPfaffian
      (B.submatrix (pfaffianMinorIndex (0 : Fin (2*k+1))) (pfaffianMinorIndex 0)) =
      pairedMatrixPfaffianWith (pfaffianPairTail e)
        (A.submatrix (fun p : {i : ι // i ≠ e 0} × Fin 2 => (p.1.val,p.2))
          (fun p : {i : ι // i ≠ e 0} × Fin 2 => (p.1.val,p.2))) := by
    unfold pairedMatrixPfaffianWith
    apply congrArg matrixPfaffian
    ext i j
    simp only [B, q, pfaffianMinorIndex, Fin.succAbove_zero,
      submatrix_apply, pfaffianPairEnumeration_after_head]
  change matrixPfaffian C = matrixPfaffian B + c * _
  rw [ht, htail]

end KacLimitSet2611
