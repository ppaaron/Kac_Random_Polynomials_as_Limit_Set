import KacLimitSet2611.GaussianPairedSignMoments
import KacLimitSet2611.GridDifferenceMatrices
import KacLimitSet2611.EndpointGridDeterminant

/-! The smooth and jump parts of the Gaussian endpoint matrix on a grid. -/

open Matrix Fin
open scoped BigOperators

namespace KacLimitSet2611

def endpointBlockEquiv (ι : Type*) : ι ⊕ ι ≃ ι × Fin 2 where
  toFun := Sum.elim (fun i => (i,0)) (fun i => (i,1))
  invFun := fun x => if x.2 = 0 then Sum.inl x.1 else Sum.inr x.1
  left_inv := fun x => by rcases x with i | i <;> simp
  right_inv := fun x => by obtain ⟨i,j⟩ := x; fin_cases j <;> rfl

def nodeSelectionMatrix {ι ν : Type*} [DecidableEq ν] (f : ι → ν) : Matrix ι ν ℝ :=
  Matrix.of fun i j => if j = f i then 1 else 0

theorem nodeSelectionMatrix_mul_kernel {ι κ ν : Type*} [Fintype ν] [DecidableEq ν]
    (f : ι → ν) (g : κ → ν) (H : Matrix ν ν ℝ) :
    nodeSelectionMatrix f * H * (nodeSelectionMatrix g).transpose = H.submatrix f g := by
  ext i j
  simp [nodeSelectionMatrix, Matrix.mul_apply, ite_mul, mul_ite]

theorem cellAverageMatrix_eq_selection (N : ℕ) :
    cellAverageMatrix N =
      (1/2:ℝ) • (nodeSelectionMatrix (Fin.castSucc : Fin N → Fin (N+1)) +
        nodeSelectionMatrix Fin.succ) := by
  ext i j
  simp only [cellAverageMatrix, nodeSelectionMatrix, Matrix.of_apply, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul, mul_add, mul_ite, mul_one, mul_zero, add_comm]

theorem cellDifferenceMatrix_eq_selection (N : ℕ) :
    cellDifferenceMatrix N =
      nodeSelectionMatrix (Fin.succ : Fin N → Fin (N+1)) - nodeSelectionMatrix Fin.castSucc := rfl

def pairJump {ι : Type*} [LinearOrder ι] (a b : ι × Fin 2) : ℝ :=
  (if pairBefore a b then 1 else 0) - (if pairBefore b a then 1 else 0)

private theorem pairBefore_or_reverse {ι : Type*} [LinearOrder ι] {a b : ι × Fin 2}
    (h : a ≠ b) : pairBefore a b ∨ pairBefore b a := by
  rcases lt_trichotomy a.1 b.1 with h₁ | h₁ | h₁
  · exact Or.inl (Or.inl h₁)
  · rcases lt_trichotomy a.2 b.2 with h₂ | h₂ | h₂
    · exact Or.inl (Or.inr ⟨h₁,h₂⟩)
    · exact (h (Prod.ext h₁ h₂)).elim
    · exact Or.inr (Or.inr ⟨h₁.symm,h₂⟩)
  · exact Or.inr (Or.inl h₁)

theorem gaussianPairSignMatrix_apply_add_jump {ι : Type*} [LinearOrder ι]
    (l r : ι → ℝ) (a b : ι × Fin 2) :
    gaussianPairSignMatrix l r a b =
      gaussianOrderedSignKernel (gaussianPairValue l r a) (gaussianPairValue l r b)-1+pairJump a b := by
  by_cases h : a = b
  · subst b
    simp [gaussianPairSignMatrix, pairJump, pairBefore]
  · rcases pairBefore_or_reverse h with h₁ | h₁
    · simp only [gaussianPairSignMatrix, pairJump, Matrix.of_apply, if_pos h₁,
        if_neg (pairBefore_asymm h₁), sub_zero]
      ring
    · simp only [gaussianPairSignMatrix, pairJump, Matrix.of_apply, if_pos h₁,
        if_neg (pairBefore_asymm h₁), zero_sub]
      linarith [gaussianOrderedSignKernel_add_flip (gaussianPairValue l r a) (gaussianPairValue l r b)]

noncomputable def gaussianSmoothNodeMatrix {N : ℕ} (x : Fin (N+1) → ℝ) :
    Matrix (Fin (N+1)) (Fin (N+1)) ℝ :=
  Matrix.of fun i j => gaussianOrderedSignKernel (x i) (x j)-1

theorem gaussianSmoothNodeMatrix_skew {N : ℕ} (x : Fin (N+1) → ℝ) :
    (gaussianSmoothNodeMatrix x).transpose = -(gaussianSmoothNodeMatrix x) := by
  ext i j
  simp only [gaussianSmoothNodeMatrix, Matrix.of_apply, Matrix.transpose_apply, Matrix.neg_apply]
  linarith [gaussianOrderedSignKernel_add_flip (x i) (x j)]

private theorem gridPairJump_same {N : ℕ} (i j : Fin N) (s : Fin 2) :
    pairJump (i,s) (j,s) = cellSignMatrix N i j := by
  simp [pairJump, pairBefore, cellSignMatrix_apply]

private theorem gridPairJump_forward {N : ℕ} (i j : Fin N) :
    pairJump (i,0) (j,1) = cellSignMatrix N i j + (1 : Matrix (Fin N) (Fin N) ℝ) i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [pairJump, pairBefore, h, h.asymm, h.ne, cellSignMatrix_apply]
  · norm_num [pairJump, pairBefore, cellSignMatrix_apply]
  · simp [pairJump, pairBefore, h, h.asymm, h.ne', cellSignMatrix_apply]

private theorem gridPairJump_backward {N : ℕ} (i j : Fin N) :
    pairJump (i,1) (j,0) = cellSignMatrix N i j - (1 : Matrix (Fin N) (Fin N) ℝ) i j := by
  have he : pairJump (i,1) (j,0) = -pairJump (j,0) (i,1) := by simp [pairJump, neg_sub]
  rw [he, gridPairJump_forward]
  simp only [cellSignMatrix_apply, Matrix.one_apply, eq_comm]
  ring

theorem gaussianPairSignMatrix_grid_blocks {N : ℕ} (x : Fin (N+1) → ℝ) :
    let L := nodeSelectionMatrix (Fin.castSucc : Fin N → Fin (N+1))
    let R := nodeSelectionMatrix (Fin.succ : Fin N → Fin (N+1))
    let E := endpointBlockEquiv (Fin N)
    let S := cellSignMatrix N
    (gaussianPairSignMatrix (fun i => x i.castSucc) (fun i => x i.succ)).submatrix E E =
      (fromRows L R)*gaussianSmoothNodeMatrix x*(fromRows L R).transpose +
        fromBlocks S (S+1) (S-1) S := by
  dsimp only
  rw [transpose_fromRows, fromRows_mul, fromRows_mul_fromCols]
  simp only [nodeSelectionMatrix_mul_kernel]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [endpointBlockEquiv, gaussianPairSignMatrix_apply_add_jump, gaussianPairValue,
      gaussianSmoothNodeMatrix, gridPairJump_same, gridPairJump_forward, gridPairJump_backward]

theorem gaussianSmoothNodeMatrix_endpoint_quad_zero {N : ℕ} (x : Fin (N+1) → ℝ) :
    cellLeftEndpointMatrix N * gaussianSmoothNodeMatrix x * (cellLeftEndpointMatrix N).transpose = 0 := by
  change nodeSelectionMatrix (fun _ : Fin N => (0 : Fin (N+1))) * gaussianSmoothNodeMatrix x *
    (nodeSelectionMatrix (fun _ : Fin N => (0 : Fin (N+1)))).transpose = 0
  rw [nodeSelectionMatrix_mul_kernel]
  ext i j
  simp [gaussianSmoothNodeMatrix]

end KacLimitSet2611
