import KacLimitSet2611.GaussianGridEigenvalues

/-! The weighted scalar bulk is diagonally similar to a positive
definite symmetric matrix on sufficiently fine grids. -/
open Matrix
open scoped Matrix BigOperators

namespace KacLimitSet2611

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def bulkScale (x : ℝ) : ℝ := Real.sqrt (1+x^2)

theorem one_le_bulkScale (x : ℝ) : 1 ≤ bulkScale x := by
  calc
    (1:ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ bulkScale x := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg x))

theorem bulkScale_sq (x : ℝ) : (bulkScale x)^2 = 1+x^2 :=
  Real.sq_sqrt (by positivity)

noncomputable def weightedSymBulkMatrix (A : Matrix ι ι ℝ) (d : ι → ℝ) : Matrix ι ι ℝ :=
  let V := diagonal (fun i => 2*d i*bulkScale (d i))
  1+V*A*V

noncomputable def weightedBulkMatrix (A : Matrix ι ι ℝ) (d : ι → ℝ) : Matrix ι ι ℝ :=
  (diagonal (fun i => (bulkScale (d i))⁻¹))*weightedSymBulkMatrix A d*
    (diagonal (fun i => bulkScale (d i)))

theorem weightedBulkMatrix_eq (A : Matrix ι ι ℝ) (d : ι → ℝ) :
    let W := diagonal d
    weightedBulkMatrix A d = 1+(4:ℝ) • (W*A*W*(1+W*W)) := by
  dsimp only
  ext i j
  simp only [weightedBulkMatrix,weightedSymBulkMatrix,Matrix.mul_add,Matrix.mul_one,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,diagonal_mul_diagonal,Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  have hi : bulkScale (d i) ≠ 0 := ne_of_gt (zero_lt_one.trans_le (one_le_bulkScale _))
  have hsq := bulkScale_sq (d j)
  by_cases hij : i=j
  · subst j
    simp only [one_apply_eq,diagonal_apply_eq]
    field_simp [hi]
    calc
      _ = 1+(4*d i*d i*A i i)*(bulkScale (d i))^2 := by ring
      _ = _ := by rw [hsq]; ring
  · simp only [one_apply_ne hij,diagonal_apply_ne _ hij,zero_add]
    field_simp [hi]
    rw [← hsq]
    ring

theorem euclideanVectorNorm_diagonal_mulVec_le (d v : ι → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hd : ∀ i, |d i| ≤ C) :
    euclideanVectorNorm (diagonal d *ᵥ v) ≤ C*euclideanVectorNorm v := by
  apply (sq_le_sq₀ (euclideanVectorNorm_nonneg _) (mul_nonneg hC (euclideanVectorNorm_nonneg _))).mp
  rw [mul_pow,euclideanVectorNorm_sq,euclideanVectorNorm_sq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mulVec_diagonal,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← sq_abs (d i)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hd i) 2

private theorem diagonal_bulkScale_inv_mul (d : ι → ℝ) :
    diagonal (fun i => (bulkScale (d i))⁻¹)*diagonal (fun i => bulkScale (d i)) = 1 := by
  rw [diagonal_mul_diagonal]
  have h : ∀ i, (bulkScale (d i))⁻¹*bulkScale (d i) = 1 :=
    fun i => inv_mul_cancel₀ (ne_of_gt (zero_lt_one.trans_le (one_le_bulkScale _)))
  simp only [h,diagonal_one]

theorem weightedBulkMatrix_det (A : Matrix ι ι ℝ) (d : ι → ℝ) :
    (weightedBulkMatrix A d).det = (weightedSymBulkMatrix A d).det := by
  let E := diagonal (fun i => bulkScale (d i))
  let F := diagonal (fun i => (bulkScale (d i))⁻¹)
  change (F*weightedSymBulkMatrix A d*E).det = _
  rw [det_mul,det_mul,show F.det*(weightedSymBulkMatrix A d).det*E.det =
    (F.det*E.det)*(weightedSymBulkMatrix A d).det by ring,
    ← det_mul,diagonal_bulkScale_inv_mul,det_one,one_mul]

theorem weightedBulkMatrix_inv_norm_le (A : Matrix ι ι ℝ) (d : ι → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hd : ∀ i, bulkScale (d i) ≤ C)
    (hco : ∀ v : ι → ℝ, (1/2:ℝ)*(euclideanVectorNorm v)^2 ≤
      v ⬝ᵥ (weightedSymBulkMatrix A d) *ᵥ v) (v : ι → ℝ) :
    euclideanVectorNorm ((weightedBulkMatrix A d)⁻¹ *ᵥ v) ≤
      (2*C)*euclideanVectorNorm v := by
  let E := diagonal (fun i => bulkScale (d i))
  let F := diagonal (fun i => (bulkScale (d i))⁻¹)
  let S := weightedSymBulkMatrix A d
  have hs : IsUnit S.det := matrix_isUnit_det_of_coercive S (by norm_num) hco
  have hFE : F*E = 1 := diagonal_bulkScale_inv_mul d
  have hEF : E*F = 1 := mul_eq_one_comm.mp hFE
  have hInv : (weightedBulkMatrix A d)⁻¹ = F*S⁻¹*E := by
    apply Matrix.inv_eq_left_inv
    change (F*S⁻¹*E)*(F*S*E) = 1
    calc
      _ = F*(S⁻¹*(E*F)*S)*E := by noncomm_ring
      _ = _ := by rw [hEF,Matrix.mul_one,S.nonsing_inv_mul hs,Matrix.mul_one,hFE]
  have hF (w : ι → ℝ) : euclideanVectorNorm (F *ᵥ w) ≤ euclideanVectorNorm w := by
    have hb (i : ι) : |(bulkScale (d i))⁻¹| ≤ 1 := by
      have h := one_le_bulkScale (d i)
      rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans h))]
      exact inv_le_one₀ (zero_lt_one.trans_le h) |>.mpr h
    simpa only [F,one_mul] using euclideanVectorNorm_diagonal_mulVec_le _ w zero_le_one hb
  have hE : euclideanVectorNorm (E *ᵥ v) ≤ C*euclideanVectorNorm v :=
    euclideanVectorNorm_diagonal_mulVec_le _ v hC
      (fun i => by rw [abs_of_nonneg (zero_le_one.trans (one_le_bulkScale _))]; exact hd i)
  rw [hInv,← mulVec_mulVec,← mulVec_mulVec]
  calc
    _ ≤ euclideanVectorNorm (S⁻¹ *ᵥ E *ᵥ v) := hF _
    _ ≤ euclideanVectorNorm (E *ᵥ v)/(1/2:ℝ) :=
      norm_inv_mulVec_le_of_coercive S hs (by norm_num) hco _
    _ ≤ (C*euclideanVectorNorm v)/(1/2:ℝ) := div_le_div_of_nonneg_right hE (by norm_num)
    _ = _ := by ring

end KacLimitSet2611
