import KacLimitSet2611.DerivedKernelBlockReduction

/-! The endpoint averaging and difference congruence for a grid sign matrix.
After the congruence, multiplication by the inverse symplectic matrix gives
the blocks needed for the integration reduction. -/

open Matrix

namespace KacLimitSet2611

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def avgDiffChange : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks ((1/2:ℝ) • 1) ((1/2:ℝ) • 1) (-1) 1

def pairSymplectic : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks 0 1 (-1) 0

private def pairSymplecticInv : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks 0 (-1) 1 0

private theorem det_avgDiffChange :
    (avgDiffChange (ι := ι)).det = 1 := by
  unfold avgDiffChange
  rw [det_fromBlocks_one₂₂]
  have he : (1/2:ℝ) • (1 : Matrix ι ι ℝ) - (1/2:ℝ) • (1 : Matrix ι ι ℝ) * (-1) = 1 := by
    rw [mul_neg, mul_one, sub_neg_eq_add, ← add_smul]
    norm_num
  rw [he, det_one]

private theorem det_pairSymplecticInv : (pairSymplecticInv (ι := ι)).det = 1 := by
  let P : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks 1 (-1) 0 1
  let Q : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks 1 0 1 1
  have he : P*Q*P = pairSymplecticInv := by
    simp [P, Q, pairSymplecticInv, fromBlocks_multiply]
  rw [← he, det_mul, det_mul]
  simp [P,Q]

private theorem avgDiffChange_skewJump (S : Matrix ι ι ℝ) :
    avgDiffChange * fromBlocks S (S+1) (S-1) S * avgDiffChange.transpose =
      fromBlocks S 1 (-1) 0 := by
  unfold avgDiffChange
  rw [fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_inj]
  simp only [transpose_smul, transpose_one, transpose_neg, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, mul_one, neg_mul, mul_neg]
  exact ⟨by module, by module, by module, by module⟩

private theorem avgDiffChange_symplectic :
    avgDiffChange (ι := ι) * pairSymplectic * avgDiffChange.transpose = pairSymplectic := by
  simpa only [zero_add, zero_sub] using avgDiffChange_skewJump (0 : Matrix ι ι ℝ)

theorem det_endpoint_grid_to_derived {ν : Type*} [Fintype ν] (p : ℝ)
    (L R : Matrix ι ν ℝ) (H : Matrix ν ν ℝ) (S : Matrix ι ι ℝ) :
    let P := (1/2:ℝ) • (L+R)
    let D := R-L
    ((1-p) • pairSymplectic + p • ((fromRows L R)*H*(fromRows L R).transpose +
      fromBlocks S (S+1) (S-1) S)).det =
    (fromBlocks (1-p • (D*H*P.transpose)) (-(p • (D*H*D.transpose)))
      (p • (P*H*P.transpose+S)) (1+p • (P*H*D.transpose))).det := by
  dsimp only
  let P := (1/2:ℝ) • (L+R)
  let D := R-L
  let F := fromRows L R
  let T := avgDiffChange (ι := ι)
  let M := (1-p) • pairSymplectic+p • (F*H*F.transpose+fromBlocks S (S+1) (S-1) S)
  have hF : T*F = fromRows P D := by
    simp [T, F, avgDiffChange, fromBlocks_mul_fromRows, Matrix.smul_mul, ← smul_add, P, D, sub_eq_neg_add]
  have hH : T*(F*H*F.transpose)*T.transpose =
      fromBlocks (P*H*P.transpose) (P*H*D.transpose) (D*H*P.transpose) (D*H*D.transpose) := by
    calc
      _ = (T*F)*H*(T*F).transpose := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hF, Matrix.transpose_fromRows, fromRows_mul, fromRows_mul_fromCols]
  have hM : T*M*T.transpose =
      fromBlocks (p • (P*H*P.transpose+S)) (1+p • (P*H*D.transpose))
        (-1+p • (D*H*P.transpose)) (p • (D*H*D.transpose)) := by
    have he : T*M*T.transpose = (1-p) • pairSymplectic +
        p • (fromBlocks (P*H*P.transpose) (P*H*D.transpose) (D*H*P.transpose) (D*H*D.transpose) +
          fromBlocks S 1 (-1) 0) := by
      simp only [M, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        hH, T, avgDiffChange_symplectic, avgDiffChange_skewJump]
    rw [he]
    simp only [pairSymplectic, fromBlocks_add, fromBlocks_smul, fromBlocks_inj,
      smul_zero, zero_add, add_zero, true_and, and_true]
    constructor <;> module
  have hR : pairSymplecticInv * (T*M*T.transpose) =
      fromBlocks (1-p • (D*H*P.transpose)) (-(p • (D*H*D.transpose)))
        (p • (P*H*P.transpose+S)) (1+p • (P*H*D.transpose)) := by
    rw [hM]
    simp [pairSymplecticInv, fromBlocks_multiply, sub_eq_add_neg, add_comm]
  change M.det = _
  rw [← hR, det_mul, det_mul, det_mul, det_transpose, det_pairSymplecticInv,
    show T.det = 1 from det_avgDiffChange, one_mul, mul_one, one_mul]

end KacLimitSet2611
