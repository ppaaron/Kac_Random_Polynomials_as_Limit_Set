import KacLimitSet2611.RealMatrixCoercivity

/-! Complex parameters of a real symmetric matrix retain the same
orthogonal diagonalization. -/
open Matrix
open scoped Matrix BigOperators

namespace KacLimitSet2611

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem mapped_real_unitary (U : unitary (Matrix ι ι ℝ)) :
    let V : Matrix ι ι ℝ := U
    let W := V.map Complex.ofReal
    W*W.transpose = 1 ∧ W.transpose*W = 1 := by
  dsimp only
  let V : Matrix ι ι ℝ := U
  let φ : Matrix ι ι ℝ →+* Matrix ι ι ℂ := Complex.ofRealHom.mapMatrix
  have h₁ : V*V.transpose = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_mul_star_self U
  have h₂ : V.transpose*V = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_star_mul_self U
  constructor
  · change φ V*φ V.transpose = 1
    rw [← map_mul,h₁,map_one]
  · change φ V.transpose*φ V = 1
    rw [← map_mul,h₂,map_one]

private theorem complex_real_matrix_diagonalization (A : Matrix ι ι ℝ)
    (hA : A.IsHermitian) (q : ℂ) :
    let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
    let V := U.map Complex.ofReal
    1+q • A.map Complex.ofReal =
      V*diagonal (fun i => 1+q*(hA.eigenvalues i : ℂ))*V.transpose := by
  dsimp only
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  let V := U.map Complex.ofReal
  let D := diagonal (fun i => (hA.eigenvalues i:ℂ))
  let φ : Matrix ι ι ℝ →+* Matrix ι ι ℂ := Complex.ofRealHom.mapMatrix
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  change A = U*diagonal hA.eigenvalues*Uᴴ at h
  rw [conjTranspose_eq_transpose_of_trivial] at h
  have hmap : A.map Complex.ofReal = V*D*V.transpose := by
    change φ A = φ U*D*φ U.transpose
    rw [h,map_mul,map_mul]
    congr 1
    congr 1
    ext i j
    by_cases hij : i=j
    · subst j
      simp [D,φ,diagonal_apply_eq]
    · simp [D,φ,diagonal_apply_ne _ hij]
  have hd : diagonal (fun i => 1+q*(hA.eigenvalues i:ℂ)) = 1+q • D := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp [D,smul_eq_mul]
    · simp [D,hij]
  change _ = V*diagonal _*V.transpose
  rw [hd,hmap,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.mul_smul,Matrix.smul_mul,
    (mapped_real_unitary hA.eigenvectorUnitary).1]

theorem det_complex_real_matrix_one_add (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (q : ℂ) :
    (1+q • A.map Complex.ofReal).det = ∏ i, (1+q*(hA.eigenvalues i:ℂ)) := by
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  let V := U.map Complex.ofReal
  let D := diagonal (fun i => 1+q*(hA.eigenvalues i:ℂ))
  rw [complex_real_matrix_diagonalization A hA q]
  change (V*D*V.transpose).det = _
  calc
    _ = (V*V.transpose).det*D.det := by rw [det_mul,det_mul,det_mul]; ring
    _ = _ := by rw [(mapped_real_unitary hA.eigenvectorUnitary).1,det_one,one_mul,det_diagonal]

private theorem euclideanVectorNorm_transpose_real_unitary (U : unitary (Matrix ι ι ℝ))
    (v : ι → ℝ) :
    euclideanVectorNorm ((U : Matrix ι ι ℝ).transpose *ᵥ v) = euclideanVectorNorm v := by
  let V : Matrix ι ι ℝ := U
  have h₁ : V*V.transpose = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_mul_star_self U
  have h : (V.transpose *ᵥ v) ⬝ᵥ (V.transpose *ᵥ v) = v ⬝ᵥ v := by
    rw [dotProduct_mulVec,vecMul_mulVec,transpose_transpose,h₁,vecMul_one]
  apply (sq_eq_sq₀ (euclideanVectorNorm_nonneg _) (euclideanVectorNorm_nonneg _)).mp
  simp only [euclideanVectorNorm_sq]
  simpa only [dotProduct,pow_two] using h

theorem norm_complex_real_matrix_inv_bilinear_le
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (q : ℂ) (a b : ι → ℝ)
    {c : ℝ} (hc : 0 < c) (hmin : ∀ i, c ≤ ‖1+q*(hA.eigenvalues i:ℂ)‖) :
    ‖(fun i => (a i:ℂ)) ⬝ᵥ ((1+q • A.map Complex.ofReal)⁻¹ *ᵥ (fun i => (b i:ℂ)))‖ ≤
      c⁻¹*(euclideanVectorNorm a*euclideanVectorNorm b) := by
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  let V := U.map Complex.ofReal
  let R := 1+q • A.map Complex.ofReal
  let w (i : ι) := 1+q*(hA.eigenvalues i:ℂ)
  let D := diagonal w
  let T := diagonal (fun i => (w i)⁻¹)
  have hV := mapped_real_unitary hA.eigenvectorUnitary
  have hR : R = V*D*V.transpose := complex_real_matrix_diagonalization A hA q
  have hn (i : ι) : w i ≠ 0 := norm_pos_iff.mp (hc.trans_le (hmin i))
  have hTD : T*D = 1 := by
    change diagonal (fun i => (w i)⁻¹)*diagonal w = 1
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i=j
    · subst j
      simp [inv_mul_cancel₀ (hn i)]
    · simp [hij]
  have hinv : R⁻¹ = V*T*V.transpose := by
    apply Matrix.inv_eq_left_inv
    rw [hR]
    calc
      _ = V*(T*(V.transpose*V)*D)*V.transpose := by noncomm_ring
      _ = 1 := by
        rw [show V.transpose*V = 1 from hV.2,Matrix.mul_one,hTD,Matrix.mul_one,hV.1]
  let x := U.transpose *ᵥ a
  let y := U.transpose *ᵥ b
  have hcast (u : ι → ℝ) : V.transpose *ᵥ (fun i => (u i:ℂ)) =
      fun i => ((U.transpose *ᵥ u) i : ℂ) := by
    funext i
    exact (RingHom.map_mulVec Complex.ofRealHom U.transpose u i).symm
  have hcast' : (fun i => (a i:ℂ)) ᵥ* V = fun i => (x i:ℂ) := by
    rw [← hcast a, ← vecMul_transpose,transpose_transpose]
  have hsum : ‖(fun i => (a i:ℂ)) ⬝ᵥ R⁻¹ *ᵥ (fun i => (b i:ℂ))‖ =
      ‖∑ i, (x i:ℂ)*((w i)⁻¹*(y i:ℂ))‖ := by
    rw [hinv, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hcast', hcast b]
    simp only [dotProduct,T,mulVec_diagonal,y]
  change ‖(fun i => (a i:ℂ)) ⬝ᵥ R⁻¹ *ᵥ (fun i => (b i:ℂ))‖ ≤ _
  rw [hsum]
  have hv (i : ι) : ‖(w i)⁻¹‖ ≤ c⁻¹ := by
    rw [norm_inv]
    exact inv_le_inv₀ (hc.trans_le (hmin i)) hc |>.mpr (hmin i)
  have hnorm (u : ι → ℝ) : euclideanVectorNorm (fun i => |u i|) = euclideanVectorNorm u := by
    apply (sq_eq_sq₀ (euclideanVectorNorm_nonneg _) (euclideanVectorNorm_nonneg _)).mp
    simp only [euclideanVectorNorm_sq,sq_abs]
  have hCS : (∑ i, |x i| * |y i|) ≤ euclideanVectorNorm a*euclideanVectorNorm b := by
    let vx : ι → ℝ := fun i => |x i|
    let vy : ι → ℝ := fun i => |y i|
    have h := abs_dotProduct_le_euclideanVectorNorm vx vy
    rw [abs_of_nonneg (Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)))] at h
    change _ ≤ euclideanVectorNorm (fun i => |x i|)*euclideanVectorNorm (fun i => |y i|) at h
    rw [hnorm,hnorm,euclideanVectorNorm_transpose_real_unitary hA.eigenvectorUnitary,
      euclideanVectorNorm_transpose_real_unitary hA.eigenvectorUnitary] at h
    exact h
  calc
    _ ≤ ∑ i, ‖(x i:ℂ)*((w i)⁻¹*(y i:ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ i, c⁻¹*(|x i| * |y i|) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
      calc
        _ ≤ |x i| * (c⁻¹*|y i|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hv i) (abs_nonneg _)) (abs_nonneg _)
        _ = _ := by ring
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hCS (inv_nonneg.mpr hc.le)

end KacLimitSet2611
