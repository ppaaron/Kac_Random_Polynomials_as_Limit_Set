import KacLimitSet2611.GaussianRegression

/-! The exact covariance determinant in arbitrary finite dimension. -/

open scoped BigOperators
open ProbabilityTheory

namespace KacLimitSet2611

noncomputable def sechCovarianceMatrix {n : ℕ} (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => sechCovariance (u i) (u j)

private def splitFin (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv := by
    rintro (_ | i)
    · rfl
    · simp
  right_inv := by
    intro i
    induction i using Fin.cases with
    | zero => rfl
    | succ i => simp

theorem sechCovarianceMatrix_det_succ {n : ℕ} (u : Fin (n + 1) → ℝ) :
    (sechCovarianceMatrix u).det =
      (∏ i : Fin n, Real.tanh (u i.succ - u 0) ^ 2) *
        (sechCovarianceMatrix (fun i => u i.succ)).det := by
  let D := sechCovarianceMatrix (fun i : Fin n => u i.succ)
  let B : Matrix Unit (Fin n) ℝ := fun _ j => sechCovariance (u 0) (u j.succ)
  let C : Matrix (Fin n) Unit ℝ := fun i _ => sechCovariance (u i.succ) (u 0)
  let d : Fin n → ℝ := fun i => Real.tanh (u i.succ - u 0)
  have hblock :
      (sechCovarianceMatrix u).submatrix (splitFin n) (splitFin n) =
        Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) B C D := by
    ext (i | i) (j | j)
    · cases i
      cases j
      simp [splitFin, sechCovarianceMatrix, sechCovariance_self]
    · rfl
    · rfl
    · rfl
  have hschur : D - C * B = Matrix.diagonal d * D * Matrix.diagonal d := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply (M := C) (N := B), Fintype.sum_unique,
      Matrix.mul_diagonal, Matrix.diagonal_mul, D, B, C, d, sechCovarianceMatrix]
    rw [sechCovariance_schur]
    ring
  rw [← Matrix.det_submatrix_equiv_self (splitFin n), hblock,
    Matrix.det_fromBlocks_one₁₁, hschur, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, Finset.prod_pow]
  ring

theorem sechCovarianceMatrix_det_pair_product {n : ℕ} (u : Fin n → ℝ) :
    (sechCovarianceMatrix u).det =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        Real.tanh (u j - u i) ^ 2 := by
  simp_rw [Finset.prod_filter]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sechCovarianceMatrix_det_succ, ih, Fin.prod_univ_succ]
    congr 1
    · rw [Fin.prod_univ_succ]
      simp
    · apply Finset.prod_congr rfl
      intro i _
      rw [Fin.prod_univ_succ]
      simp

theorem sechCovarianceMatrix_det_nonneg {n : ℕ} (u : Fin n → ℝ) :
    0 ≤ (sechCovarianceMatrix u).det := by
  rw [sechCovarianceMatrix_det_pair_product]
  exact Finset.prod_nonneg (fun i _ => Finset.prod_nonneg (fun j _ => sq_nonneg _))

theorem sechCovarianceMatrix_det_pos {n : ℕ} {u : Fin n → ℝ} (hu : Function.Injective u) :
    0 < (sechCovarianceMatrix u).det := by
  rw [sechCovarianceMatrix_det_pair_product]
  refine Finset.prod_pos (fun i _ => Finset.prod_pos (fun j hj => sq_pos_of_ne_zero ?_))
  have hij := (Finset.mem_filter.mp hj).2
  intro ht
  exact (ne_of_gt hij) (hu (sub_eq_zero.mp
    (Real.tanh_injective (ht.trans Real.tanh_zero.symm))))

theorem sechCovarianceMatrix_det_le_one {n : ℕ} (u : Fin n → ℝ) :
    (sechCovarianceMatrix u).det ≤ 1 := by
  rw [sechCovarianceMatrix_det_pair_product]
  refine Finset.prod_le_one (fun i _ => Finset.prod_nonneg (fun j _ => sq_nonneg _))
    (fun i _ => Finset.prod_le_one (fun j _ => sq_nonneg _) (fun j _ => ?_))
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one _).le

theorem gaussianRegularProcess_covariance_det_pair_product {n : ℕ} (u : Fin n → ℝ) :
    (Matrix.of (fun i j : Fin n => covariance (gaussianRegularProcess (u i))
      (gaussianRegularProcess (u j)) gaussianCoefficientMeasure)).det =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        Real.tanh (u j - u i) ^ 2 := by
  have h : (Matrix.of (fun i j : Fin n => covariance (gaussianRegularProcess (u i))
      (gaussianRegularProcess (u j)) gaussianCoefficientMeasure)) = sechCovarianceMatrix u := by
    ext i j
    exact gaussianRegularProcess_covariance _ _
  rw [h, sechCovarianceMatrix_det_pair_product]

theorem sechCovarianceMatrix_det_eq_abs_scale_product {n : ℕ} (u : Fin n → ℝ) :
    (sechCovarianceMatrix u).det =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i),
        |Real.tanh (u i - u j)| := by
  rw [sechCovarianceMatrix_det_pair_product]
  simp_rw [Finset.prod_filter]
  let a : Fin n → Fin n → ℝ := fun i j => if i < j then |Real.tanh (u j-u i)| else 1
  have hsym (i j : Fin n) : |Real.tanh (u i-u j)| = |Real.tanh (u j-u i)| := by
    rw [← neg_sub (u i) (u j), Real.tanh_neg, abs_neg]
  have hrow (i : Fin n) :
      (∏ j : Fin n, if j ≠ i then |Real.tanh (u i-u j)| else 1) =
        (∏ j, a i j) * (∏ j, a j i) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [a, hij, hij.not_gt, ne_of_gt hij, hsym i j]
    · simp [a]
    · simp [a, hji, hji.not_gt, hji.ne]
  simp_rw [hrow]
  rw [Finset.prod_mul_distrib, Finset.prod_comm (f := fun i j => a j i), ← pow_two]
  simp_rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  by_cases hij : i < j <;> simp [a, hij, sq_abs]

end KacLimitSet2611
