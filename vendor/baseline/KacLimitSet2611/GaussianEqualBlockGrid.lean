import KacLimitSet2611.GaussianGridKernelBlocks

/-! Equal-length segments with separate primitives. Internal boundaries
have separate node labels and the same global spatial coordinate. -/
open Matrix
open scoped Matrix

namespace KacLimitSet2611

def equalBlockCellEquiv (k N : ℕ) : Fin N × Fin k ≃ Fin (k*N) :=
  (Equiv.prodComm (Fin N) (Fin k)).trans finProdFinEquiv

theorem equalBlockCellEquiv_val (k N : ℕ) (i : Fin N) (b : Fin k) :
    (equalBlockCellEquiv k N (i,b)).val = i.val+N*b.val := rfl

def equalBlockNode (k N : ℕ) (p : Fin (N+1) × Fin k) : Fin (k*N+1) :=
  ⟨p.1.val+N*p.2.val, by
    apply Nat.lt_succ_of_le
    calc
      _ ≤ N*p.2.val+N := by
        have h := Nat.le_of_lt_succ p.1.isLt
        omega
      _ = (p.2.val+1)*N := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm N p.2.val]
      _ ≤ _ := Nat.mul_le_mul_right N p.2.isLt⟩

theorem equalBlockNode_castSucc (k N : ℕ) (p : Fin N × Fin k) :
    equalBlockNode k N (p.1.castSucc,p.2) = (equalBlockCellEquiv k N p).castSucc := by
  rcases p with ⟨i,b⟩
  rfl

theorem equalBlockNode_succ (k N : ℕ) (p : Fin N × Fin k) :
    equalBlockNode k N (p.1.succ,p.2) = (equalBlockCellEquiv k N p).succ := by
  rcases p with ⟨i,b⟩
  apply Fin.ext
  change i.val+1+N*b.val = (i.val+N*b.val)+1
  omega

theorem equalBlockCellEquiv_lt_of_block_lt {k N : ℕ} (i j : Fin N) {b c : Fin k}
    (hbc : b < c) : equalBlockCellEquiv k N (i,b) < equalBlockCellEquiv k N (j,c) := by
  rw [Fin.lt_def,equalBlockCellEquiv_val,equalBlockCellEquiv_val]
  have h := Nat.mul_le_mul_right N (Nat.succ_le_of_lt (Fin.lt_def.mp hbc))
  rw [Nat.succ_mul, Nat.mul_comm b.val N, Nat.mul_comm c.val N] at h
  have hi := i.isLt
  omega

theorem equalBlockCellEquiv_lt_same_block_iff {k N : ℕ} (i j : Fin N) (b : Fin k) :
    equalBlockCellEquiv k N (i,b) < equalBlockCellEquiv k N (j,b) ↔ i<j := by
  simp only [Fin.lt_def,equalBlockCellEquiv_val]
  omega

theorem cellSignMatrix_eq_within_add_between (k N : ℕ) :
    let e := equalBlockCellEquiv k N
    let J : Matrix (Fin N × Fin k) (Fin k) ℝ := nodeSelectionMatrix Prod.snd
    (cellSignMatrix (k*N)).submatrix e e =
      blockDiagonal (fun _ : Fin k => cellSignMatrix N) + J*cellSignMatrix k*J.transpose := by
  dsimp only
  rw [nodeSelectionMatrix_mul_kernel]
  ext ⟨i,b⟩ ⟨j,c⟩
  rcases lt_trichotomy b c with h | rfl | h
  · have he := equalBlockCellEquiv_lt_of_block_lt i j h
    simp [cellSignMatrix_apply,blockDiagonal_apply_ne _ _ _ h.ne,h,h.asymm,he,he.asymm]
  · simp [cellSignMatrix_apply,blockDiagonal_apply_eq,equalBlockCellEquiv_lt_same_block_iff]
  · have he := equalBlockCellEquiv_lt_of_block_lt j i h
    simp [cellSignMatrix_apply,blockDiagonal_apply_ne _ _ _ h.ne',h,h.asymm,he,he.asymm]

theorem blockDiagonal_cellAverage_eq (k N : ℕ) :
    blockDiagonal (fun _ : Fin k => cellAverageMatrix N) =
      blockDiagonal (fun _ : Fin k => cellIntegralMatrix N) *
        blockDiagonal (fun _ : Fin k => cellDifferenceMatrix N) +
          blockDiagonal (fun _ : Fin k => cellLeftEndpointMatrix N) := by
  rw [← blockDiagonal_mul, ← blockDiagonal_add]
  simp only [cellAverageMatrix_eq_integral_add_endpoint]
  rfl

theorem blockDiagonal_cellSign_eq (k N : ℕ) :
    blockDiagonal (fun _ : Fin k => cellSignMatrix N) =
      (blockDiagonal (fun _ : Fin k => cellIntegralMatrix N)).transpose -
        blockDiagonal (fun _ : Fin k => cellIntegralMatrix N) := by
  rw [blockDiagonal_transpose,← blockDiagonal_sub]
  rfl

theorem blockDiagonal_cellDifference_transpose_mul_sign (k N : ℕ) :
    (blockDiagonal (fun _ : Fin k => cellDifferenceMatrix N)).transpose *
        blockDiagonal (fun _ : Fin k => cellSignMatrix N) =
      (2:ℝ) • (blockDiagonal (fun _ : Fin k => cellAverageMatrix N)).transpose -
      (blockDiagonal (fun _ : Fin k => cellLeftEndpointMatrix N)).transpose -
      (blockDiagonal (fun _ : Fin k => cellRightEndpointMatrix N)).transpose := by
  simp only [blockDiagonal_transpose,← blockDiagonal_mul,← blockDiagonal_smul,
    ← blockDiagonal_sub,cellDifferenceMatrix_transpose_mul_sign]
  rfl

theorem nodeSelectionMatrix_mul_selection {α β γ : Type*} [Fintype β]
    [DecidableEq β] [DecidableEq γ] (f : α → β) (g : β → γ) :
    nodeSelectionMatrix f*nodeSelectionMatrix g = nodeSelectionMatrix (g ∘ f) := by
  ext i j
  rw [mul_apply, Finset.sum_eq_single (f i) (fun x _ hx => by simp [nodeSelectionMatrix,hx]) (by simp)]
  simp [nodeSelectionMatrix]

theorem blockDiagonal_nodeSelectionMatrix {α β κ : Type*} [DecidableEq β] [DecidableEq κ]
    (f : α → β) :
    blockDiagonal (fun _ : κ => nodeSelectionMatrix f) =
      nodeSelectionMatrix (fun (p : α × κ) => (f p.1,p.2)) := by
  ext ⟨i,b⟩ ⟨j,c⟩
  by_cases h : b=c
  · subst c
    simp [nodeSelectionMatrix]
  · simp [blockDiagonal_apply_ne _ _ _ h,nodeSelectionMatrix,Ne.symm h]

private theorem blockDiagonal_finSelection_map_nodes {k N : ℕ}
    (f : Fin N → Fin (N+1)) (g : Fin (k*N) → Fin (k*N+1))
    (h : ∀ p : Fin N × Fin k, equalBlockNode k N (f p.1,p.2) = g (equalBlockCellEquiv k N p)) :
    blockDiagonal (fun _ : Fin k => nodeSelectionMatrix f)*nodeSelectionMatrix (equalBlockNode k N) =
      (nodeSelectionMatrix g).submatrix (equalBlockCellEquiv k N) id := by
  rw [blockDiagonal_nodeSelectionMatrix,nodeSelectionMatrix_mul_selection]
  ext p j
  simp only [nodeSelectionMatrix,Matrix.of_apply,Function.comp_apply,submatrix_apply,id_eq,h]

theorem blockDiagonal_cellDifference_map_nodes (k N : ℕ) :
    blockDiagonal (fun _ : Fin k => cellDifferenceMatrix N)*nodeSelectionMatrix (equalBlockNode k N) =
      (cellDifferenceMatrix (k*N)).submatrix (equalBlockCellEquiv k N) id := by
  rw [cellDifferenceMatrix_eq_selection,cellDifferenceMatrix_eq_selection]
  change blockDiagonal ((fun _ : Fin k => nodeSelectionMatrix (Fin.succ : Fin N → Fin (N+1))) -
    (fun _ : Fin k => nodeSelectionMatrix (Fin.castSucc : Fin N → Fin (N+1)))) *
      nodeSelectionMatrix (equalBlockNode k N) = _
  rw [blockDiagonal_sub,Matrix.sub_mul,submatrix_sub,
    blockDiagonal_finSelection_map_nodes _ _ (equalBlockNode_succ k N),
    blockDiagonal_finSelection_map_nodes _ _ (equalBlockNode_castSucc k N)]
  rfl

theorem blockDiagonal_cellAverage_map_nodes (k N : ℕ) :
    blockDiagonal (fun _ : Fin k => cellAverageMatrix N)*nodeSelectionMatrix (equalBlockNode k N) =
      (cellAverageMatrix (k*N)).submatrix (equalBlockCellEquiv k N) id := by
  rw [cellAverageMatrix_eq_selection,cellAverageMatrix_eq_selection]
  change blockDiagonal ((1/2:ℝ) •
    ((fun _ : Fin k => nodeSelectionMatrix (Fin.castSucc : Fin N → Fin (N+1))) +
    (fun _ : Fin k => nodeSelectionMatrix (Fin.succ : Fin N → Fin (N+1))))) *
      nodeSelectionMatrix (equalBlockNode k N) = _
  rw [blockDiagonal_smul,blockDiagonal_add,Matrix.smul_mul,Matrix.add_mul,submatrix_smul,
    submatrix_add,blockDiagonal_finSelection_map_nodes _ _ (equalBlockNode_castSucc k N),
    blockDiagonal_finSelection_map_nodes _ _ (equalBlockNode_succ k N)]
  rfl

end KacLimitSet2611
