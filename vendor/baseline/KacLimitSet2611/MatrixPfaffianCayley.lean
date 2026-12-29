import KacLimitSet2611.MatrixPfaffianLaplace

/-! Cayley's identity for an arbitrary real skew matrix of even dimension,
by eliminating a two-dimensional pivot and then taking a limit at a zero pivot. -/

open Matrix
open scoped BigOperators Topology

namespace KacLimitSet2611

private theorem skew_diag_zero {ι : Type*} {A : Matrix ι ι ℝ}
    (hA : A.transpose = -A) (i : ι) : A i i = 0 := by
  have hi : A i i = -A i i := congrFun (congrFun hA i) i
  linarith

private theorem exists_skew_block_elimination {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (hA : A.transpose = -A) (hD : IsUnit A.toBlocks₁₁.det) :
    ∃ P : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ, ∃ C : Matrix κ κ ℝ,
      P.det = 1 ∧ C.transpose = -C ∧ P*A*P.transpose = fromBlocks A.toBlocks₁₁ 0 0 C := by
  let D := A.toBlocks₁₁
  let Y := A.toBlocks₁₂
  let Z := A.toBlocks₂₁
  let U := -(Z*D⁻¹)
  let C := U*Y + A.toBlocks₂₂
  let P := fromBlocks (1 : Matrix ι ι ℝ) 0 U (1 : Matrix κ κ ℝ)
  have hUA : U * D = -Z := by
    dsimp only [U]
    rw [Matrix.neg_mul, Matrix.nonsing_inv_mul_cancel_right D Z hD]
  have hleft : P*A = fromBlocks D Y 0 C := by
    change fromBlocks 1 0 U 1 * A = _
    conv_lhs =>
      arg 2
      rw [← fromBlocks_toBlocks A]
    rw [fromBlocks_multiply, fromBlocks_inj]
    change (1 * D + 0 * Z = D) ∧ (1 * Y + 0 * A.toBlocks₂₂ = Y) ∧
      (U * D + 1 * Z = 0) ∧ (U * Y + 1 * A.toBlocks₂₂ = C)
    simp [hUA, C]
  have he : P*A*P.transpose = fromBlocks D (D*U.transpose+Y) 0 C := by
    rw [hleft]
    simp [P, fromBlocks_transpose, fromBlocks_multiply]
  have hs := matrix_congruence_skew hA P
  rw [he] at hs
  have hY : D*U.transpose+Y = 0 := by
    ext i j
    have h := congrFun (congrFun hs (Sum.inr j)) (Sum.inl i)
    simpa only [transpose_apply, neg_apply, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      zero_apply, neg_zero] using h
  have hC := matrix_submatrix_skew hs Sum.inr
  exact ⟨P, C, by simp [P], hC, he.trans (by rw [hY])⟩

private def pfaffianHeadEquiv (k : ℕ) : (Fin 2 ⊕ Fin (2*k)) ≃ Fin (2*(k+1)) :=
  finSumFinEquiv.trans (finCongr (by omega))

@[simp] private theorem pfaffianHeadEquiv_left_zero (k : ℕ) :
    pfaffianHeadEquiv k (Sum.inl 0) = 0 := by ext; rfl

@[simp] private theorem pfaffianHeadEquiv_left_one (k : ℕ) :
    pfaffianHeadEquiv k (Sum.inl 1) = (0 : Fin (2*k+1)).succ := by ext; rfl

@[simp] private theorem pfaffianHeadEquiv_right (k : ℕ) (i : Fin (2*k)) :
    pfaffianHeadEquiv k (Sum.inr i) = i.succ.succ := by
  ext
  change 2+i.val = i.val+1+1
  omega

private theorem matrixPfaffian_head_block {k : ℕ} (D : Matrix (Fin 2) (Fin 2) ℝ)
    (C : Matrix (Fin (2*k)) (Fin (2*k)) ℝ) (hD : D.transpose = -D) (hC : C.transpose = -C) :
    matrixPfaffian (reindex (pfaffianHeadEquiv k) (pfaffianHeadEquiv k) (fromBlocks D 0 0 C)) =
      D 0 1 * matrixPfaffian C := by
  let e := pfaffianHeadEquiv k
  let R := reindex e e (fromBlocks D 0 0 C)
  have hs : (fromBlocks D (0 : Matrix (Fin 2) (Fin (2*k)) ℝ) 0 C).transpose =
      -(fromBlocks D 0 0 C) := by
    rw [fromBlocks_transpose, hD, hC, transpose_zero, transpose_zero]
    ext a b
    rcases a with a | a <;> rcases b with b | b <;> simp
  have hR : R.transpose = -R := matrix_submatrix_skew hs e.symm
  have hzero : e.symm (0 : Fin (2*(k+1))) = Sum.inl 0 := e.symm_apply_eq.mpr (by simp [e])
  have hone : e.symm (0 : Fin (2*k+1)).succ = Sum.inl 1 := e.symm_apply_eq.mpr (by simp [e])
  have htail (i : Fin (2*k)) : e.symm i.succ.succ = Sum.inr i := e.symm_apply_eq.mpr (by simp [e])
  have hminor : R.submatrix (pfaffianMinorIndex (0 : Fin (2*k+1))) (pfaffianMinorIndex 0) = C := by
    ext i j
    simp only [R, pfaffianMinorIndex, Fin.succAbove_zero, submatrix_apply, reindex_apply, htail,
      fromBlocks_apply₂₂]
  change matrixPfaffian R = _
  rw [matrixPfaffian_laplace R hR, Fin.sum_univ_succ, hminor]
  simp only [Fin.val_zero, pow_zero, one_mul, R, reindex_apply, submatrix_apply, hzero, hone, htail,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]

private theorem matrixPfaffian_sq_of_nonzero_pivot {k : ℕ}
    (ih : ∀ (C : Matrix (Fin (2*k)) (Fin (2*k)) ℝ), C.transpose = -C →
      (matrixPfaffian C)^2 = C.det)
    (A : Matrix (Fin (2*(k+1))) (Fin (2*(k+1))) ℝ) (hA : A.transpose = -A)
    (hp : A 0 (0 : Fin (2*k+1)).succ ≠ 0) :
    (matrixPfaffian A)^2 = A.det := by
  let e := pfaffianHeadEquiv k
  let U := A.submatrix e e
  let D := U.toBlocks₁₁
  have hU : U.transpose = -U := matrix_submatrix_skew hA e
  have hD : D.transpose = -D := matrix_submatrix_skew hU Sum.inl
  have hd01 : D 0 1 = A 0 (0 : Fin (2*k+1)).succ := by
    change A (e (Sum.inl 0)) (e (Sum.inl 1)) = _
    simp [e]
  have hd10 : D 1 0 = -D 0 1 := congrFun (congrFun hD 0) 1
  have hdd : D.det = (D 0 1)^2 := by
    rw [Matrix.det_fin_two, skew_diag_zero hD 0, skew_diag_zero hD 1, hd10]
    ring
  have hdunit : IsUnit D.det := isUnit_iff_ne_zero.mpr (by rw [hdd, hd01]; exact pow_ne_zero _ hp)
  obtain ⟨P,C,hP,hC,hPC⟩ := exists_skew_block_elimination U hU hdunit
  let R := reindex e e P
  have hR : R.det = 1 := (det_reindex_self _ _).trans hP
  have hcong : R*A*R.transpose = reindex e e (fromBlocks D 0 0 C) := by
    have h := congrArg (reindex e e) hPC
    rw [← reindexAlgEquiv_apply ℝ ℝ, reindexAlgEquiv_mul, reindexAlgEquiv_mul] at h
    simpa only [reindexAlgEquiv_apply, ← transpose_reindex, R, U, D, reindex_apply,
      submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] using h
  have hf := matrixPfaffian_congruence A R hA
  rw [hcong, matrixPfaffian_head_block D C hD hC, hR, one_mul] at hf
  calc
    _ = (D 0 1)^2 * C.det := by rw [← hf, mul_pow, ih C hC]
    _ = (reindex e e (fromBlocks D 0 0 C)).det := by
      rw [det_reindex_self, det_fromBlocks_zero₂₁, hdd]
    _ = A.det := by rw [← hcong, det_mul, det_mul, det_transpose, hR, one_mul, mul_one]

private theorem matrixPfaffian_sq_of_zero_pivot {k : ℕ}
    (ih : ∀ (C : Matrix (Fin (2*k)) (Fin (2*k)) ℝ), C.transpose = -C →
      (matrixPfaffian C)^2 = C.det)
    (A : Matrix (Fin (2*(k+1))) (Fin (2*(k+1))) ℝ) (hA : A.transpose = -A)
    (hp : A 0 (0 : Fin (2*k+1)).succ = 0) :
    (matrixPfaffian A)^2 = A.det := by
  let j : Fin (2*(k+1)) := (0 : Fin (2*k+1)).succ
  let E : Matrix (Fin (2*(k+1))) (Fin (2*(k+1))) ℝ :=
    Matrix.of fun i l => if i = 0 ∧ l = j then 1 else 0
  let F (t : ℝ) := A + t • (E-E.transpose)
  have hF (t : ℝ) : (F t).transpose = -(F t) := by
    simp only [F, transpose_add, transpose_smul, transpose_sub, transpose_transpose, hA, neg_add,
      ← smul_neg, neg_sub]
  have hF01 (t : ℝ) : F t 0 j = t := by
    have hj : j ≠ 0 := (Fin.succ_pos _).ne'
    change A 0 j + t*(E 0 j - E j 0) = t
    rw [show A 0 j = 0 from hp]
    simp [E, hj]
  have hFcont (i l : Fin (2*(k+1))) : Continuous (fun t => F t i l) := by
    change Continuous (fun t : ℝ => A i l + t*((E-E.transpose) i l))
    fun_prop
  have hleft := (continuous_matrixPfaffian_of_skew F hF hFcont).pow 2
  have hright : Continuous (fun t => (F t).det) := (continuous_matrix hFcont).matrix_det
  have he : (fun t => (matrixPfaffian (F t))^2) =ᶠ[𝓝[≠] (0:ℝ)] (fun t => (F t).det) := by
    filter_upwards [self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ))] with t ht
    apply matrixPfaffian_sq_of_nonzero_pivot ih _ (hF t)
    rw [show F t 0 (0 : Fin (2*k+1)).succ = _ from hF01 t]
    exact ht
  have hh := tendsto_nhds_unique_of_eventuallyEq
    (hleft.continuousAt.continuousWithinAt : ContinuousWithinAt _ ({0}ᶜ : Set ℝ) 0)
    (hright.continuousAt.continuousWithinAt : ContinuousWithinAt _ ({0}ᶜ : Set ℝ) 0) he
  simpa only [F, zero_smul, add_zero] using hh

theorem matrixPfaffian_sq_eq_det (k : ℕ) (A : Matrix (Fin (2*k)) (Fin (2*k)) ℝ)
    (hA : A.transpose = -A) : (matrixPfaffian A)^2 = A.det := by
  induction k with
  | zero => simp [matrixPfaffian_zero]
  | succ k ih =>
      by_cases hp : A 0 (0 : Fin (2*k+1)).succ = 0
      · exact matrixPfaffian_sq_of_zero_pivot ih A hA hp
      · exact matrixPfaffian_sq_of_nonzero_pivot ih A hA hp

end KacLimitSet2611
