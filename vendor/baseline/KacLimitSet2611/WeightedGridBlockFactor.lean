import KacLimitSet2611.WeightedGridElimination
import KacLimitSet2611.WeightedBulkMatrix
import KacLimitSet2611.BlockRankFactor

/-! A piecewise constant tilt produces a scalar bulk and two endpoint
columns per interval in the weighted zero-count determinant. -/
open Matrix
open scoped Matrix

namespace KacLimitSet2611

variable {ι ν κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν] [Fintype κ] [DecidableEq κ]

/-- The endpoint columns after both block eliminations. -/
theorem det_weighted_grid_block_factor
    (D P : Matrix ι ν ℝ) (H : Matrix ν ν ℝ) (S S₀ I₀ : Matrix ι ι ℝ)
    (J : Matrix ι κ ℝ) (l r : Matrix κ ν ℝ) (S₁ Q₁ : Matrix κ κ ℝ) (d : ι → ℝ)
    (hP : P=I₀*D+J*l) (hS₀ : S₀=I₀.transpose-I₀)
    (hS : S=S₀+J*S₁*J.transpose)
    (hD : D.transpose*S₀=(2:ℝ) • P.transpose-(J*l).transpose-(J*r).transpose)
    (hI : diagonal d*I₀=I₀*diagonal d)
    (hW : diagonal d*S₀=S₀*diagonal d)
    (hJ : J.transpose*diagonal d*(1+diagonal d*diagonal d)=Q₁*(J.transpose*diagonal d)) :
    let W := diagonal d
    let B := W*D*H*D.transpose*W
    let U := W*J
    let X := W*D*H*l.transpose
    let Y := l*H*D.transpose*W
    let F := -(l*H*l.transpose+S₁)
    let G := -W*D*H*(l.transpose+r.transpose)*Q₁
    let Q := -((1+W*W)*S₀)
    let Z := F*U.transpose+Y*Q
    let T := (1/2:ℝ) • (D*H*P.transpose)
    let R := weightedBulkMatrix T d
    let U₁ := fromCols (X+G) (-(B*U))
    let U₂ := fromCols (0 : Matrix ι κ ℝ) U
    let V₁ := fromRows U.transpose Z
    let V₂ := fromRows (0 : Matrix κ ι ℝ) (-Y)
    IsUnit R.det →
      (fromBlocks (1+(W*D)*H*(W*P).transpose) ((W*D)*H*(W*D).transpose)
        (-((W*P)*H*(W*P).transpose+W*S*W)) (1-(W*P)*H*(W*D).transpose)).det =
        R.det*(1+V₁*R⁻¹*U₁+V₂*U₂).det := by
  dsimp only
  let W := diagonal d
  let B := W*D*H*D.transpose*W
  let U := W*J
  let X := W*D*H*l.transpose
  let Y := l*H*D.transpose*W
  let F := -(l*H*l.transpose+S₁)
  let G := -W*D*H*(l.transpose+r.transpose)*Q₁
  let Q := -((1+W*W)*S₀)
  let Z := F*U.transpose+Y*Q
  let T := (1/2:ℝ) • (D*H*P.transpose)
  let R := weightedBulkMatrix T d
  let U₁ := fromCols (X+G) (-(B*U))
  let U₂ := fromCols (0 : Matrix ι κ ℝ) U
  let V₁ := fromRows U.transpose Z
  let V₂ := fromRows (0 : Matrix κ ι ℝ) (-Y)
  change IsUnit R.det → _ = R.det*(1+V₁*R⁻¹*U₁+V₂*U₂).det
  intro hR
  have hWt : W.transpose = W := diagonal_transpose _
  have hUt : U.transpose = J.transpose*W := by
    change (W*J).transpose = _
    rw [transpose_mul,hWt]
  have hPt : W*P=I₀*(W*D)+U*l := by
    rw [hP,Matrix.mul_add,← Matrix.mul_assoc,hI]
    simp only [W,U,Matrix.mul_assoc]
  have hX : (W*D)*H*(U*l).transpose=X*U.transpose := by
    rw [transpose_mul]
    simp only [X,Matrix.mul_assoc]
  have hB : (W*D)*H*(W*D).transpose=B := by
    rw [transpose_mul,hWt]
    simp only [B,Matrix.mul_assoc]
  have hY : (U*l)*H*(W*D).transpose=U*Y := by
    rw [transpose_mul,hWt]
    simp only [Y,Matrix.mul_assoc]
  have hQ : I₀-I₀.transpose-((U*l)*H*(U*l).transpose+W*S*W) = Q+U*F*U.transpose := by
    have h₀ : I₀ - I₀.transpose = -S₀ := by rw [hS₀,neg_sub]
    have h₁ : W*S₀*W = W*W*S₀ := by rw [Matrix.mul_assoc,←hW,←Matrix.mul_assoc]
    rw [h₀,hS,transpose_mul,Matrix.mul_add,Matrix.add_mul,h₁]
    unfold Q F
    rw [hUt]
    unfold U
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_neg,Matrix.neg_mul,Matrix.one_mul,
      Matrix.mul_assoc]
    abel
  have hBU : 1-B*Q=R+G*U.transpose := by
    have h₀ : (1+W*W)*S₀ = S₀*(1+W*W) := by
      rw [Matrix.add_mul,Matrix.mul_add,one_mul,mul_one,Matrix.mul_assoc,hW,← Matrix.mul_assoc,hW]
      simp only [W,Matrix.mul_assoc]
    have h₁ : W*(1+W*W)*S₀ = S₀*W*(1+W*W) := by
      rw [Matrix.mul_assoc,h₀,← Matrix.mul_assoc,hW,Matrix.mul_assoc]
    have h₂ : W*D*H*D.transpose*W*((1+W*W)*S₀) =
        (W*D*H)*(D.transpose*S₀)*(W*(1+W*W)) := by
      simpa only [Matrix.mul_assoc] using
        congrArg (fun M : Matrix ι ι ℝ => (W*D*H*D.transpose)*M) h₁
    have h₃ : W*D*H*((2:ℝ) • P.transpose)*(W*(1+W*W)) =
        (4:ℝ) • (W*T*W*(1+W*W)) := by
      unfold T
      simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,Matrix.mul_assoc]
      norm_num
    have hR' : R=1+(4:ℝ) • (W*T*W*(1+W*W)) := weightedBulkMatrix_eq T d
    dsimp only [Q,B]
    rw [Matrix.mul_neg,sub_neg_eq_add,h₂,hD,Matrix.mul_sub,Matrix.mul_sub,
      Matrix.sub_mul,Matrix.sub_mul,h₃,hR']
    simp only [transpose_mul]
    have hEnd (e : Matrix κ ν ℝ) :
        W*D*H*(e.transpose*J.transpose)*(W*(1+W*W)) =
          (W*D*H*e.transpose*Q₁)*U.transpose := by
      have he := hJ
      change J.transpose*W*(1+W*W)=Q₁*(J.transpose*W) at he
      calc
        _ = (W*D*H*e.transpose)*(J.transpose*W*(1+W*W)) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [he,hUt]; simp only [Matrix.mul_assoc]
    rw [hEnd l,hEnd r]
    unfold G
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.neg_mul,Matrix.mul_assoc]
    abel
  have hZ : U*F*U.transpose+(U*Y)*Q=U*Z := by
    simp only [Z,Matrix.mul_add,Matrix.mul_assoc]
  rw [det_derived_weighted_reduce_integration _ _ (U*l) H _ I₀ hPt,hB,hX,hY,hQ,
    det_weighted_grid_isolate_bulk, hZ, hBU]
  have hM : fromBlocks (R+G*U.transpose+X*U.transpose-B*(U*Z)) (B*(U*Y))
      (U*Z) (1-U*Y) = fromBlocks R 0 0 1 + fromRows U₁ U₂*fromCols V₁ V₂ := by
    rw [fromRows_mul_fromCols,fromBlocks_add,fromBlocks_inj]
    refine ⟨?_,?_,?_,?_⟩
    all_goals
      simp only [U₁,U₂,V₁,V₂,fromCols_mul_fromRows,Matrix.mul_zero,Matrix.zero_mul,
        zero_add,Matrix.add_mul,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc] <;> abel
  rw [hM,det_block_diag_add_low_rank R hR]

end KacLimitSet2611
