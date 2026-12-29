import KacLimitSet2611.WeightedGridGeneratingFunction
import KacLimitSet2611.WeightedGridElimination
import KacLimitSet2611.GaussianGridWienerHopfApproximation

/-! Endpoint averaging and differencing for a uniformly spaced grid
with one weight per cell. -/
open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix BigOperators

namespace KacLimitSet2611

private theorem sum_weighted_edge_blocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) :
    (∑ i, c i • pairedSkewEdge i).submatrix (endpointBlockEquiv ι) (endpointBlockEquiv ι) =
      fromBlocks 0 (diagonal c) (-(diagonal c)) 0 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [endpointBlockEquiv,Matrix.sum_apply,pairedSkewEdge]
  · simp only [Matrix.submatrix_apply,endpointBlockEquiv,Equiv.coe_fn_mk,Sum.elim_inl,
      Sum.elim_inr,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,fromBlocks_apply₁₂]
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [pairedSkewEdge,Ne.symm hk]) (by simp)]
    by_cases hij : i=j
    · subst j
      simp [pairedSkewEdge]
    · simp [pairedSkewEdge,hij,Ne.symm hij]
  · simp only [Matrix.submatrix_apply,endpointBlockEquiv,Equiv.coe_fn_mk,Sum.elim_inl,
      Sum.elim_inr,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,fromBlocks_apply₂₁,neg_apply]
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [pairedSkewEdge,Ne.symm hk]) (by simp)]
    by_cases hij : i=j
    · subst j
      simp [pairedSkewEdge]
    · simp [pairedSkewEdge,hij,Ne.symm hij]
  · simp [endpointBlockEquiv,Matrix.sum_apply,pairedSkewEdge]

private theorem pairScaledMatrix_endpoint_blocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (A : Matrix (ι × Fin 2) (ι × Fin 2) ℝ) :
    let e := endpointBlockEquiv ι
    let W := diagonal d
    (pairScaledMatrix d A).submatrix e e =
      fromBlocks W 0 0 W * (A.submatrix e e) * fromBlocks W 0 0 W := by
  dsimp only
  let W := diagonal d
  have he : fromBlocks W 0 0 W = diagonal (Sum.elim d d) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [W,diagonal_apply]
  rw [he]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [pairScaledMatrix,endpointBlockEquiv,mul_diagonal,diagonal_mul]

theorem gaussianWeightedGrid_mgf_sq_reduced {N : ℕ} (x : Fin (N+1) → ℝ) (hx : Monotone x)
    (θ : Fin N → ℝ) (hθ : ∀ i, 0 ≤ θ i) :
    let l := fun i : Fin N => x i.castSucc
    let r := fun i : Fin N => x i.succ
    let W := diagonal (fun i => Real.sqrt ((Real.exp (θ i)-1)/2))
    let D := W*cellDifferenceMatrix N
    let P := W*cellAverageMatrix N
    let H := gaussianSmoothNodeMatrix x
    let S := W*cellSignMatrix N*W
    (mgf (gaussianWeightedSignValue l r θ) gaussianCoefficientMeasure 1)^2 =
      (fromBlocks (1+D*H*P.transpose) (D*H*D.transpose) (-(P*H*P.transpose+S))
        (1-P*H*D.transpose)).det := by
  dsimp only
  let l (i : Fin N) := x i.castSucc
  let r (i : Fin N) := x i.succ
  let d (i : Fin N) := Real.sqrt ((Real.exp (θ i)-1)/2)
  let W := diagonal d
  let H := gaussianSmoothNodeMatrix x
  let S₀ := cellSignMatrix N
  let S := W*S₀*W
  let A := nodeSelectionMatrix (Fin.castSucc : Fin N → Fin (N+1))
  let B := nodeSelectionMatrix (Fin.succ : Fin N → Fin (N+1))
  let C := fromBlocks W 0 0 W
  let e := endpointBlockEquiv (Fin N)
  let X := fromRows (W*A) (W*B)
  let G := gaussianWeightedGeneratingMatrix l r θ
  have hlr (i : Fin N) : l i ≤ r i := hx (Fin.le_def.mpr (Nat.le_succ _))
  have hs (i j : Fin N) (hij : i < j) : r i ≤ l j := hx (Fin.le_def.mpr (Fin.lt_def.mp hij))
  change (mgf (gaussianWeightedSignValue l r θ) gaussianCoefficientMeasure 1)^2 = _
  rw [gaussianWeightedSign_mgf_sq_eq_det l r θ hlr hs hθ, ← det_submatrix_equiv_self e]
  have hc : C*(fromRows A B) = X := by
    simp [C,X,fromBlocks_mul_fromRows]
  have ht : C.transpose = C := by simp [C,W,diagonal_transpose]
  have hKernel : C*(fromRows A B*H*(fromRows A B).transpose)*C = X*H*X.transpose := by
    rw [← hc,transpose_mul,ht]
    simp only [Matrix.mul_assoc]
  have hJump : C*fromBlocks S₀ (S₀+1) (S₀-1) S₀*C =
      fromBlocks S (S+W*W) (S-W*W) S := by
    unfold C
    rw [fromBlocks_multiply,fromBlocks_multiply,fromBlocks_inj]
    simp [S,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul]
  have hEdge : diagonal (fun i => (1+(d i)^2)) = 1+W*W := by
    change diagonal (fun i => 1+(d i)^2) = 1+diagonal d*diagonal d
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases h : i=j
    · subst j
      simp [pow_two]
    · simp [h]
  have hBlock : G.submatrix e e = pairSymplectic-X*H*X.transpose-fromBlocks S S S S := by
    change -(pairScaledMatrix d (gaussianPairSignMatrix l r)).submatrix e e +
      (∑ i,(1+(d i)^2) • pairedSkewEdge i).submatrix e e = _
    rw [pairScaledMatrix_endpoint_blocks,show (gaussianPairSignMatrix l r).submatrix e e =
      fromRows A B*H*(fromRows A B).transpose+fromBlocks S₀ (S₀+1) (S₀-1) S₀ from
        gaussianPairSignMatrix_grid_blocks x,sum_weighted_edge_blocks,hEdge]
    rw [Matrix.mul_add,Matrix.add_mul,hKernel,hJump]
    have he : -fromBlocks S (S+W*W) (S-W*W) S +
        fromBlocks 0 (1+W*W) (-(1+W*W)) 0 =
        pairSymplectic-fromBlocks S S S S := by
      simp only [pairSymplectic,sub_eq_add_neg,fromBlocks_neg,fromBlocks_add,fromBlocks_inj]
      exact ⟨by simp,by abel,by abel,by simp⟩
    rw [neg_add,add_assoc,he]
    abel
  change (G.submatrix e e).det = _
  rw [hBlock]
  have hD : W*B-W*A = W*cellDifferenceMatrix N := by
    rw [← Matrix.mul_sub,cellDifferenceMatrix_eq_selection]
  have hP : (1/2:ℝ) • (W*A+W*B) = W*cellAverageMatrix N := by
    rw [← Matrix.mul_add,← Matrix.mul_smul,cellAverageMatrix_eq_selection]
  have he := det_grid_weighted_to_derived (W*A) (W*B) H S
  dsimp only at he
  rw [hD,hP] at he
  exact he

end KacLimitSet2611
