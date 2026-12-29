import KacLimitSet2611.GaussianEqualBlockGrid
import KacLimitSet2611.WeightedUniformGrid

/-! The global grid expressed in cell and interval coordinates. -/
open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix BigOperators

namespace KacLimitSet2611

abbrev EqualBlockCells (k N : ℕ) := Fin N × Fin k

def blockGridIndicator (k N : ℕ) : Matrix (EqualBlockCells k N) (Fin k) ℝ :=
  nodeSelectionMatrix Prod.snd

def blockGridLeftNode (k N : ℕ) (b : Fin k) : Fin (k*N+1) := equalBlockNode k N (0,b)

def blockGridRightNode (k N : ℕ) (b : Fin k) : Fin (k*N+1) :=
  equalBlockNode k N (Fin.last N,b)

def blockGridDifference (k N : ℕ) : Matrix (EqualBlockCells k N) (Fin (k*N+1)) ℝ :=
  (cellDifferenceMatrix (k*N)).submatrix (equalBlockCellEquiv k N) id

noncomputable def blockGridAverage (k N : ℕ) : Matrix (EqualBlockCells k N) (Fin (k*N+1)) ℝ :=
  (cellAverageMatrix (k*N)).submatrix (equalBlockCellEquiv k N) id

private theorem blockGridEndpoint_select (k N : ℕ) (v : Fin (N+1)) :
    (blockDiagonal fun _ : Fin k => nodeSelectionMatrix (fun _ : Fin N => v)) *
        nodeSelectionMatrix (equalBlockNode k N) =
      blockGridIndicator k N*nodeSelectionMatrix (fun b => equalBlockNode k N (v,b)) := by
  rw [blockDiagonal_nodeSelectionMatrix,blockGridIndicator,nodeSelectionMatrix_mul_selection,
    nodeSelectionMatrix_mul_selection]
  rfl

theorem blockGridAverage_eq (k N : ℕ) :
    blockGridAverage k N =
      (blockDiagonal fun _ : Fin k => cellIntegralMatrix N)*blockGridDifference k N +
        blockGridIndicator k N*nodeSelectionMatrix (blockGridLeftNode k N) := by
  rw [blockGridAverage,← blockDiagonal_cellAverage_map_nodes,blockDiagonal_cellAverage_eq,
    Matrix.add_mul,Matrix.mul_assoc,blockDiagonal_cellDifference_map_nodes]
  exact congrArg (fun A => (blockDiagonal fun _ : Fin k => cellIntegralMatrix N)*
    blockGridDifference k N+A) (blockGridEndpoint_select k N 0)

theorem blockGridDifference_transpose_mul_within (k N : ℕ) :
    (blockGridDifference k N).transpose*(blockDiagonal fun _ : Fin k => cellSignMatrix N) =
      (2:ℝ) • (blockGridAverage k N).transpose -
        (blockGridIndicator k N*nodeSelectionMatrix (blockGridLeftNode k N)).transpose -
        (blockGridIndicator k N*nodeSelectionMatrix (blockGridRightNode k N)).transpose := by
  let E := nodeSelectionMatrix (equalBlockNode k N)
  have hC : (blockDiagonal fun _ : Fin k => cellLeftEndpointMatrix N)*E =
      blockGridIndicator k N*nodeSelectionMatrix (blockGridLeftNode k N) :=
    blockGridEndpoint_select k N 0
  have hE : (blockDiagonal fun _ : Fin k => cellRightEndpointMatrix N)*E =
      blockGridIndicator k N*nodeSelectionMatrix (blockGridRightNode k N) :=
    blockGridEndpoint_select k N (Fin.last N)
  rw [blockGridDifference,←blockDiagonal_cellDifference_map_nodes,transpose_mul,Matrix.mul_assoc,
    blockDiagonal_cellDifference_transpose_mul_sign,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_smul,
    ←transpose_mul,←transpose_mul,←transpose_mul,hC,hE,blockDiagonal_cellAverage_map_nodes]
  rfl

theorem diagonal_blockGrid_commute {k N : ℕ} (d : Fin k → ℝ)
    (A : Fin k → Matrix (Fin N) (Fin N) ℝ) :
    diagonal (d ∘ Prod.snd)*blockDiagonal A=blockDiagonal A*diagonal (d ∘ Prod.snd) := by
  ext ⟨i,b⟩ ⟨j,c⟩
  simp only [diagonal_mul,mul_diagonal,Function.comp_apply]
  by_cases h : b=c
  · subst c
    exact mul_comm _ _
  · rw [blockDiagonal_apply_ne _ _ _ h,mul_zero,zero_mul]

theorem blockGridIndicator_transpose_weight {k N : ℕ} (d : Fin k → ℝ) :
    let W : Matrix (EqualBlockCells k N) (EqualBlockCells k N) ℝ := diagonal (d ∘ Prod.snd)
    (blockGridIndicator k N).transpose*W*(1+W*W) =
      diagonal (fun b => 1+d b*d b)*((blockGridIndicator k N).transpose*W) := by
  dsimp only
  ext b ⟨i,c⟩
  simp only [Matrix.mul_add,Matrix.mul_one,Matrix.add_apply,diagonal_mul_diagonal,
    diagonal_mul,mul_diagonal,Function.comp_apply]
  by_cases h : c=b
  · subst c
    ring
  · have hz : (blockGridIndicator k N).transpose b (i,c) = 0 := by
      simp [blockGridIndicator,nodeSelectionMatrix,Ne.symm h]
    simp only [hz,zero_mul,add_zero,mul_zero]

theorem submatrix_mul_kernel_transpose {ι ι' ν : Type*} [Fintype ν]
    (f : ι' → ι) (A B : Matrix ι ν ℝ) (H : Matrix ν ν ℝ) :
    (A*H*B.transpose).submatrix f f = A.submatrix f id*H*(B.submatrix f id).transpose := by
  rw [transpose_submatrix]
  calc
    _ = A.submatrix f id*H.submatrix id id*B.transpose.submatrix id f := by
      rw [← submatrix_mul _ _ _ _ _ Function.bijective_id,
        ← submatrix_mul _ _ _ _ _ Function.bijective_id]
    _ = _ := rfl

theorem blockGrid_scalar_eq_submatrix {k N : ℕ} (x : Fin (k*N+1) → ℝ) :
    (1/2:ℝ) • (blockGridDifference k N*gaussianSmoothNodeMatrix x*(blockGridAverage k N).transpose) =
      (gaussianDiscreteWienerHopfMatrix x).submatrix (equalBlockCellEquiv k N)
        (equalBlockCellEquiv k N) := by
  change _ = (1/2:ℝ) • (cellDifferenceMatrix (k*N)*gaussianSmoothNodeMatrix x*
    (cellAverageMatrix (k*N)).transpose).submatrix (equalBlockCellEquiv k N) (equalBlockCellEquiv k N)
  rw [submatrix_mul_kernel_transpose]
  rfl

private theorem fromBlocks_submatrix_same_equiv {ι κ : Type*} (e : κ ≃ ι)
    (A B C D : Matrix ι ι ℝ) :
    (fromBlocks A B C D).submatrix (Equiv.sumCongr e e) (Equiv.sumCongr e e) =
      fromBlocks (A.submatrix e e) (B.submatrix e e) (C.submatrix e e) (D.submatrix e e) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> rfl

theorem gaussianWeightedGrid_mgf_sq_block_coordinates {k N : ℕ}
    (x : Fin (k*N+1) → ℝ) (hx : Monotone x) (θ : Fin k → ℝ) (hθ : ∀ b, 0 ≤ θ b) :
    let e := equalBlockCellEquiv k N
    let θ' (i : Fin (k*N)) := θ (e.symm i).2
    let W : Matrix (EqualBlockCells k N) (EqualBlockCells k N) ℝ :=
      diagonal (fun p => Real.sqrt ((Real.exp (θ p.2)-1)/2))
    let D := W*blockGridDifference k N
    let P := W*blockGridAverage k N
    let H := gaussianSmoothNodeMatrix x
    let S := W*(cellSignMatrix (k*N)).submatrix e e*W
    (mgf (gaussianWeightedSignValue (fun i => x i.castSucc) (fun i => x i.succ) θ')
        gaussianCoefficientMeasure 1)^2 =
      (fromBlocks (1+D*H*P.transpose) (D*H*D.transpose)
        (-(P*H*P.transpose+S)) (1-P*H*D.transpose)).det := by
  dsimp only
  let e := equalBlockCellEquiv k N
  let θ' (i : Fin (k*N)) := θ (e.symm i).2
  let W := diagonal (fun i => Real.sqrt ((Real.exp (θ' i)-1)/2))
  let W' : Matrix (EqualBlockCells k N) (EqualBlockCells k N) ℝ :=
    diagonal (fun p => Real.sqrt ((Real.exp (θ p.2)-1)/2))
  let D := W*cellDifferenceMatrix (k*N)
  let P := W*cellAverageMatrix (k*N)
  have hW : W.submatrix e e = W' := by
    simp [W,W',θ',submatrix_diagonal_equiv,Function.comp_def]
  have hD : D.submatrix e id = W'*blockGridDifference k N := by
    change (W*cellDifferenceMatrix (k*N)).submatrix e id = _
    rw [← submatrix_mul_equiv _ _ _ e _,hW]
    rfl
  have hP : P.submatrix e id = W'*blockGridAverage k N := by
    change (W*cellAverageMatrix (k*N)).submatrix e id = _
    rw [← submatrix_mul_equiv _ _ _ e _,hW]
    rfl
  have h := gaussianWeightedGrid_mgf_sq_reduced x hx θ' (fun i => hθ (e.symm i).2)
  dsimp only at h
  change _ = (fromBlocks (1+D*gaussianSmoothNodeMatrix x*P.transpose)
    (D*gaussianSmoothNodeMatrix x*D.transpose)
    (-(P*gaussianSmoothNodeMatrix x*P.transpose+W*cellSignMatrix (k*N)*W))
    (1-P*gaussianSmoothNodeMatrix x*D.transpose)).det at h
  rw [h,← det_submatrix_equiv_self (Equiv.sumCongr e e),fromBlocks_submatrix_same_equiv]
  have hS : (W*cellSignMatrix (k*N)*W).submatrix e e =
      W'*(cellSignMatrix (k*N)).submatrix e e*W' := by
    rw [← submatrix_mul_equiv _ _ e e e,← submatrix_mul_equiv _ _ e e e,hW]
  apply congrArg Matrix.det
  rw [fromBlocks_inj]
  refine ⟨?_,?_,?_,?_⟩
  · change (1 : Matrix (Fin (k*N)) (Fin (k*N)) ℝ).submatrix e e +
      (D*gaussianSmoothNodeMatrix x*P.transpose).submatrix e e = _
    rw [submatrix_one_equiv,submatrix_mul_kernel_transpose,hD,hP]
  · rw [submatrix_mul_kernel_transpose,hD]
  · change -((P*gaussianSmoothNodeMatrix x*P.transpose).submatrix e e+
      (W*cellSignMatrix (k*N)*W).submatrix e e) = _
    rw [submatrix_mul_kernel_transpose,hP,hS]
  · change (1 : Matrix (Fin (k*N)) (Fin (k*N)) ℝ).submatrix e e -
      (P*gaussianSmoothNodeMatrix x*D.transpose).submatrix e e = _
    rw [submatrix_one_equiv,submatrix_mul_kernel_transpose,hD,hP]

end KacLimitSet2611
