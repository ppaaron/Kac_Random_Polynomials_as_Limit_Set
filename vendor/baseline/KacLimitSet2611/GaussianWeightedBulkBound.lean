import KacLimitSet2611.GaussianBlockGridDifferences
import KacLimitSet2611.WeightedGridBlockFactor
import KacLimitSet2611.WeightedBulkCoercivity
import KacLimitSet2611.WeightedBlockCorrectionBound

/-! The joint sign generating function is controlled by the weighted
scalar bulk and a polynomial in the length of the grid. -/
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix BigOperators

namespace KacLimitSet2611

noncomputable def weightedGridTiltRoot (θ : ℝ) : ℝ := Real.sqrt ((Real.exp θ-1)/2)

noncomputable def weightedGridControl (D : ℝ) : ℝ :=
  2+D+D^2+(1+D^2)+(D+2*D*(1+D^2))+2*(1+D^2)

private theorem weightedGridControl_bounds {D : ℝ} (hD : 1≤D) :
    let C := weightedGridControl D
    1≤C ∧ 2≤C ∧ D≤C ∧ D^2≤C ∧ 1+D^2≤C ∧ D+2*D*(1+D^2)≤C ∧ 2*(1+D^2)≤C := by
  dsimp only [weightedGridControl]
  have h₀ : 0≤D := zero_le_one.trans hD
  have hm := mul_nonneg h₀ (show 0≤1+D^2 by positivity)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [h₀,sq_nonneg D,hm]

theorem gaussianWeightedGrid_mgf_sq_le_block_bulk {k N : ℕ}
    (x : Fin (k*N+1) → ℝ) (hx : Monotone x) (θ : Fin k → ℝ) (hθ : ∀ b, 0≤θ b)
    {δ L D₀ : ℝ} (hδ : 0≤δ) (hlen : δ*((k*N:ℕ):ℝ)=L)
    (hstep : ∀ i : Fin (k*N), x i.succ-x i.castSucc=δ)
    (hD₀ : 1≤D₀) (hd : ∀ b, |weightedGridTiltRoot (θ b)|≤D₀) :
    let e := equalBlockCellEquiv k N
    let d : EqualBlockCells k N → ℝ := fun p => weightedGridTiltRoot (θ p.2)
    let T := (gaussianDiscreteWienerHopfMatrix x).submatrix e e
    let A := weightedSymBulkMatrix T d
    T.IsHermitian →
    (∀ v, (1/2:ℝ)*(euclideanVectorNorm v)^2 ≤ v ⬝ᵥ A *ᵥ v) →
    (mgf (gaussianWeightedSignValue (fun i => x i.castSucc) (fun i => x i.succ)
      (fun i => θ (e.symm i).2)) gaussianCoefficientMeasure 1)^2 ≤
      A.det*(blockCorrectionConstant k (weightedGridControl D₀)*(1+L)^(3*(k+k))) := by
  dsimp only
  let e := equalBlockCellEquiv k N
  let d₀ (b : Fin k) := weightedGridTiltRoot (θ b)
  let d : EqualBlockCells k N → ℝ := d₀ ∘ Prod.snd
  let W := diagonal d
  let C := weightedGridControl D₀
  let D := blockGridDifference k N
  let P := blockGridAverage k N
  let H := gaussianSmoothNodeMatrix x
  let S := (cellSignMatrix (k*N)).submatrix e e
  let S₀ := blockDiagonal (fun _ : Fin k => cellSignMatrix N)
  let I₀ := blockDiagonal (fun _ : Fin k => cellIntegralMatrix N)
  let J := blockGridIndicator k N
  let l := nodeSelectionMatrix (blockGridLeftNode k N)
  let r := nodeSelectionMatrix (blockGridRightNode k N)
  let Q₁ := diagonal (fun b => 1+d₀ b*d₀ b)
  let B := W*D*H*D.transpose*W
  let U := W*J
  let X := W*D*H*l.transpose
  let Y := l*H*D.transpose*W
  let F := -(l*H*l.transpose+cellSignMatrix k)
  let G := -W*D*H*(l.transpose+r.transpose)*Q₁
  let Q := -((1+W*W)*S₀)
  let T := (gaussianDiscreteWienerHopfMatrix x).submatrix e e
  let R := weightedBulkMatrix T d
  let A := weightedSymBulkMatrix T d
  change T.IsHermitian → (∀ v, (1/2:ℝ)*(euclideanVectorNorm v)^2 ≤ v ⬝ᵥ A *ᵥ v) →
    _ ≤ A.det*(blockCorrectionConstant k C*(1+L)^(3*(k+k)))
  intro hT hco
  have hA : A.PosDef := weightedSymBulkMatrix_posDef T hT d hco
  have hRdet : R.det=A.det := weightedBulkMatrix_det T d
  have hRunit : IsUnit R.det := by
    rw [hRdet]
    exact isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  obtain ⟨hC,hC₂,hCD,hCB,hCQ,hCX,hCR⟩ := weightedGridControl_bounds hD₀
  have h₀ : 0≤D₀ := zero_le_one.trans hD₀
  have hd' (p : EqualBlockCells k N) : |d p|≤D₀ := hd p.2
  have hdq (b : Fin k) : 0≤1+d₀ b*d₀ b ∧ 1+d₀ b*d₀ b≤1+D₀^2 := by
    constructor
    · nlinarith [sq_nonneg (d₀ b)]
    · have h := pow_le_pow_left₀ (abs_nonneg (d₀ b)) (hd b) 2
      rw [sq_abs,pow_two (d₀ b)] at h
      exact add_le_add le_rfl h
  have hScale (p : EqualBlockCells k N) : bulkScale (d p)≤1+D₀^2 := by
    have hp := one_le_bulkScale (d p)
    have hs := bulkScale_sq (d p)
    have hq := (hdq p.2).2
    change 1+d p*d p≤_ at hq
    nlinarith [mul_nonneg (zero_le_one.trans hp) (sub_nonneg.mpr hp)]
  have hRn (v : EqualBlockCells k N → ℝ) :
      euclideanVectorNorm (R⁻¹ *ᵥ v)≤C*euclideanVectorNorm v := by
    apply (weightedBulkMatrix_inv_norm_le T d (by positivity : 0≤1+D₀^2) hScale hco v).trans
    exact mul_le_mul_of_nonneg_right hCR (euclideanVectorNorm_nonneg _)
  have hB (i j : EqualBlockCells k N) : |B i j|≤C*δ^2 := by
    have he : B=W*(D*H*D.transpose)*W := by simp only [B,Matrix.mul_assoc]
    rw [he]
    change |(diagonal d*(D*H*D.transpose)*diagonal d) i j|≤_
    rw [mul_diagonal,diagonal_mul,abs_mul,abs_mul]
    have h := abs_blockGridDifference_mul_kernel_transpose_le x hx hδ hstep i j
    calc
      _ ≤ D₀*δ^2*D₀ := mul_le_mul
        (mul_le_mul (hd' i) h (abs_nonneg _) h₀) (hd' j) (abs_nonneg _) (mul_nonneg h₀ (sq_nonneg δ))
      _ = D₀^2*δ^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCB (sq_nonneg _)
  have hU (i : EqualBlockCells k N) (b : Fin k) : |U i b|≤D₀ := by
    change |(diagonal d*J) i b|≤_
    rw [diagonal_mul]
    by_cases h : b=i.2
    · simpa [J,blockGridIndicator,nodeSelectionMatrix,h] using hd' i
    · have hz : J i b=0 := by simp [J,blockGridIndicator,nodeSelectionMatrix,h]
      rw [hz,mul_zero,abs_zero]
      exact h₀
  have hL (i : EqualBlockCells k N) (b : Fin k) : |(D*H*l.transpose) i b|≤δ :=
    abs_blockGridDifference_mul_kernel_endpoint_le x hx (blockGridLeftNode k N) hδ hstep i b
  have hE (i : EqualBlockCells k N) (b : Fin k) : |(D*H*r.transpose) i b|≤δ :=
    abs_blockGridDifference_mul_kernel_endpoint_le x hx (blockGridRightNode k N) hδ hstep i b
  have hX (i : EqualBlockCells k N) (b : Fin k) : |X i b|≤D₀*δ := by
    have he : X=diagonal d*(D*H*l.transpose) := by simp only [X,W,Matrix.mul_assoc]
    rw [he,diagonal_mul,abs_mul]
    exact mul_le_mul (hd' i) (hL i b) (abs_nonneg _) h₀
  have hY (b : Fin k) (i : EqualBlockCells k N) : |Y b i|≤C*δ := by
    have he : Y=-X.transpose := by
      unfold X Y W
      simp only [transpose_mul,transpose_transpose,diagonal_transpose,gaussianSmoothNodeMatrix_skew,
        H,Matrix.mul_neg,Matrix.neg_mul,neg_neg,Matrix.mul_assoc]
    rw [he,neg_apply,abs_neg,transpose_apply]
    exact (hX i b).trans (mul_le_mul_of_nonneg_right hCD hδ)
  have hF (b c : Fin k) : |F b c|≤C := by
    have hp : l*H*l.transpose=H.submatrix (blockGridLeftNode k N) (blockGridLeftNode k N) :=
      nodeSelectionMatrix_mul_kernel _ _ _
    change |-(l*H*l.transpose+cellSignMatrix k) b c|≤_
    rw [abs_neg,hp,Matrix.add_apply,submatrix_apply]
    exact (abs_add_le _ _).trans ((add_le_add
      (abs_gaussianSmoothNodeMatrix_le_one x _ _) (abs_cellSignMatrix_le_one b c)).trans
      (by linarith only [hC₂]))
  have hG (i : EqualBlockCells k N) (b : Fin k) : |G i b|≤(2*D₀*(1+D₀^2))*δ := by
    have he : G=-(diagonal d*(D*H*l.transpose+D*H*r.transpose)*Q₁) := by
      simp only [G,W,Matrix.neg_mul]
      rw [Matrix.mul_add,Matrix.mul_add]
      simp only [Matrix.mul_assoc]
    rw [he,neg_apply,abs_neg]
    change |(diagonal d*(D*H*l.transpose+D*H*r.transpose)*diagonal (fun b => 1+d₀ b*d₀ b)) i b|≤_
    rw [mul_diagonal,diagonal_mul,abs_mul,abs_mul,Matrix.add_apply,abs_of_nonneg (hdq b).1]
    have hsum := (abs_add_le _ _).trans (add_le_add (hL i b) (hE i b))
    calc
      _ ≤ D₀*(δ+δ)*(1+D₀^2) := mul_le_mul
        (mul_le_mul (hd' i) hsum (abs_nonneg _) h₀) (hdq b).2 (hdq b).1
        (mul_nonneg h₀ (add_nonneg hδ hδ))
      _ = _ := by ring
  have hXG (i : EqualBlockCells k N) (b : Fin k) : |(X+G) i b|≤C*δ := by
    rw [Matrix.add_apply]
    exact (abs_add_le _ _).trans ((add_le_add (hX i b) (hG i b)).trans
      (by rw [←add_mul]; exact mul_le_mul_of_nonneg_right hCX hδ))
  have hQ (i j : EqualBlockCells k N) : |Q i j|≤C := by
    have he : 1+W*W=diagonal (fun i => 1+d i*d i) := by
      change 1+diagonal d*diagonal d=_
      rw [diagonal_mul_diagonal,← diagonal_one,← diagonal_add]
    change |-(((1+W*W)*S₀) i j)|≤_
    rw [abs_neg,he,diagonal_mul,abs_mul,abs_of_nonneg (show 0≤1+d i*d i from (hdq i.2).1)]
    exact (mul_le_mul (hdq i.2).2 (abs_blockDiagonal_cellSignMatrix_le_one i j) (abs_nonneg _)
      (by positivity : 0≤1+D₀^2)).trans (by simpa only [mul_one] using hCQ)
  have hlen' : δ*(Fintype.card (EqualBlockCells k N):ℝ)=L := by
    simpa [Fintype.card_prod,Nat.mul_comm N k] using hlen
  have hbound := abs_det_block_correction_le R B Q U (X+G) F Y hδ hC hlen' hB hXG hY
    (fun i b => (hU i b).trans hCD) hF hQ hRn
  dsimp only at hbound
  have hdet := det_weighted_grid_block_factor D P H S S₀ I₀ J l r (cellSignMatrix k) Q₁ d
    (blockGridAverage_eq k N) (blockDiagonal_cellSign_eq k N)
    (cellSignMatrix_eq_within_add_between k N) (blockGridDifference_transpose_mul_within k N)
    (diagonal_blockGrid_commute d₀ _) (diagonal_blockGrid_commute d₀ _) (blockGridIndicator_transpose_weight d₀)
  dsimp only at hdet
  rw [blockGrid_scalar_eq_submatrix x] at hdet
  rw [gaussianWeightedGrid_mgf_sq_block_coordinates x hx θ hθ]
  change (fromBlocks (1+W*D*H*(W*P).transpose) (W*D*H*(W*D).transpose)
    (-(W*P*H*(W*P).transpose+W*S*W)) (1-W*P*H*(W*D).transpose)).det ≤ _
  rw [hdet hRunit]
  change R.det * _ ≤ _
  rw [hRdet]
  have h := le_trans (le_abs_self _) hbound
  simpa only [Fintype.card_fin] using mul_le_mul_of_nonneg_left h hA.det_pos.le

end KacLimitSet2611
