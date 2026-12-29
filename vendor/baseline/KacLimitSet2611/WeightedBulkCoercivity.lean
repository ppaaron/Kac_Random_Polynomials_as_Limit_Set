import KacLimitSet2611.WeightedBulkMatrix

/-! The small negative spectral error of the averaged scalar kernel
does not destroy the coercivity of the weighted scalar bulk. -/
open Matrix Filter
open scoped Matrix BigOperators Topology

namespace KacLimitSet2611

private theorem dotProduct_self_eq_euclideanVectorNorm_sq {ι : Type*} [Fintype ι]
    (v : ι → ℝ) : v ⬝ᵥ v = (euclideanVectorNorm v)^2 := by
  rw [euclideanVectorNorm_sq]
  simp only [dotProduct,pow_two]

theorem quadratic_lower_of_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) {γ : ℝ}
    (hγ : ∀ i, -γ ≤ hA.eigenvalues i) (v : ι → ℝ) :
    -γ*(euclideanVectorNorm v)^2 ≤ v ⬝ᵥ A *ᵥ v := by
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  let D := diagonal (fun i => hA.eigenvalues i+γ)
  have hU : U*U.transpose = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hd : D.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    exact neg_le_iff_add_nonneg.mp (hγ i)
  have hSpec := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] at hSpec
  change A = U*diagonal hA.eigenvalues*U.transpose at hSpec
  have hD : D = diagonal hA.eigenvalues+γ • 1 := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp [D,smul_eq_mul]
    · simp [D,hij]
  have he : A+γ • 1 = U*D*U.transpose := by
    rw [hD,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hU]
    exact congrArg (fun M : Matrix ι ι ℝ => M+γ • 1) hSpec
  have hpos : (A+γ • 1).PosSemidef := by
    have h := hd.conjTranspose_mul_mul_same U.transpose
    rw [conjTranspose_eq_transpose_of_trivial,transpose_transpose,←he] at h
    exact h
  have h := hpos.dotProduct_mulVec_nonneg v
  rw [star_trivial,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_add,
    dotProduct_smul,smul_eq_mul,dotProduct_self_eq_euclideanVectorNorm_sq] at h
  linarith

theorem weightedSymBulkMatrix_coercive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (d : ι → ℝ) {γ C : ℝ} (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    (hLo : ∀ v : ι → ℝ, -γ*(euclideanVectorNorm v)^2 ≤ v ⬝ᵥ A *ᵥ v)
    (hd : ∀ i, |2*d i*bulkScale (d i)| ≤ C) (hsmall : γ*C^2 ≤ 1/2)
    (v : ι → ℝ) :
    (1/2:ℝ)*(euclideanVectorNorm v)^2 ≤ v ⬝ᵥ weightedSymBulkMatrix A d *ᵥ v := by
  let g (i : ι) := 2*d i*bulkScale (d i)
  let V := diagonal g
  let w := V *ᵥ v
  have hW : euclideanVectorNorm w ≤ C*euclideanVectorNorm v :=
    euclideanVectorNorm_diagonal_mulVec_le g v hC hd
  have hW' : (euclideanVectorNorm w)^2 ≤ C^2*(euclideanVectorNorm v)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (euclideanVectorNorm_nonneg _) hW 2
  have hvec : v ⬝ᵥ (V*A*V) *ᵥ v = w ⬝ᵥ A *ᵥ w := by
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec]
    have ht : V.transpose=V := diagonal_transpose _
    rw [← ht,vecMul_transpose]
    simp only [ht,w]
  change _ ≤ v ⬝ᵥ (1+V*A*V) *ᵥ v
  rw [Matrix.add_mulVec,Matrix.one_mulVec,dotProduct_add,
    dotProduct_self_eq_euclideanVectorNorm_sq,hvec]
  have h₀ := mul_le_mul_of_nonneg_left hW' hγ
  have h₁ := mul_le_mul_of_nonneg_right hsmall (sq_nonneg (euclideanVectorNorm v))
  linarith only [hLo w,h₀,h₁]

theorem weightedSymBulkMatrix_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (d : ι → ℝ)
    (hco : ∀ v : ι → ℝ, (1/2:ℝ)*(euclideanVectorNorm v)^2 ≤
      v ⬝ᵥ weightedSymBulkMatrix A d *ᵥ v) :
    (weightedSymBulkMatrix A d).PosDef := by
  have hS : (weightedSymBulkMatrix A d).IsHermitian := by
    have ht : A.transpose = A := by simpa only [IsHermitian,conjTranspose_eq_transpose_of_trivial] using hA
    simp only [weightedSymBulkMatrix,IsHermitian,conjTranspose_eq_transpose_of_trivial,
      transpose_add,transpose_mul,transpose_one,diagonal_transpose,ht,Matrix.mul_assoc]
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hS
  intro v hv
  rw [star_trivial]
  have hpos : 0 < euclideanVectorNorm v := by
    apply norm_pos_iff.mpr
    intro he
    exact hv (congrArg WithLp.ofLp he)
  exact (mul_pos (by norm_num : (0:ℝ)<1/2) (sq_pos_of_pos hpos)).trans_le (hco v)

theorem eventually_weightedGaussianSymBulkMatrix_coercive {L : ℝ} (hL : 0 < L)
    (d : (m : ℕ) → Fin (m+1) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ m i, |2*d m i*bulkScale (d m i)| ≤ C) :
    ∀ᶠ m in atTop, ∀ v : Fin (m+1) → ℝ,
      (1/2:ℝ)*(euclideanVectorNorm v)^2 ≤ v ⬝ᵥ weightedSymBulkMatrix
        (gaussianDiscreteWienerHopfMatrix (gaussianUniformNodes L m)) (d m) *ᵥ v := by
  let γ (m : ℕ) := L*gaussianGridStep 0 L m/Real.pi
  have ht : Tendsto (fun m => γ m*C^2) atTop (𝓝 (0:ℝ)) := by
    simpa only [γ,mul_zero,zero_div,zero_mul] using
      (((tendsto_gaussianGridStep 0 L).const_mul L).div_const Real.pi).mul_const (C^2)
  filter_upwards [(tendsto_order.mp ht).2 (1/2) (by norm_num)] with m hm v
  have hγ : 0 ≤ γ m := by
    dsimp only [γ]
    exact div_nonneg (mul_nonneg hL.le (gaussianGridStep_pos hL m).le) Real.pi_pos.le
  have hLo := quadratic_lower_of_eigenvalues _
    (gaussianDiscreteWienerHopfMatrix_uniform_hermitian L m)
    (fun i => (gaussianGrid_eigenvalues_bounds hL m i).1)
  exact weightedSymBulkMatrix_coercive _ _ hγ hC hLo (hd m) hm.le v

end KacLimitSet2611
