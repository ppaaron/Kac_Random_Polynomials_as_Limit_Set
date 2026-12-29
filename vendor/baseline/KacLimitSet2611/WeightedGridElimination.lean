import KacLimitSet2611.EndpointGridDeterminant

/-! The grid elimination with several primitives, one chosen on each
interval. The low-rank endpoint contribution is retained explicitly. -/
open Matrix
open scoped Matrix

namespace KacLimitSet2611

variable {ι ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν]

theorem det_grid_weighted_to_derived
    (L R : Matrix ι ν ℝ) (H : Matrix ν ν ℝ) (S : Matrix ι ι ℝ) :
    let P := (1/2:ℝ) • (L+R)
    let D := R-L
    (pairSymplectic-(fromRows L R)*H*(fromRows L R).transpose-fromBlocks S S S S).det =
      (fromBlocks (1+D*H*P.transpose) (D*H*D.transpose) (-(P*H*P.transpose+S))
        (1-P*H*D.transpose)).det := by
  dsimp only
  have h := det_endpoint_grid_to_derived (-1) L R H S
  have he : fromBlocks S (S+1) (S-1) S = fromBlocks S S S S + pairSymplectic := by
    rw [pairSymplectic,fromBlocks_add]
    simp only [add_zero,sub_eq_add_neg]
  simp only [sub_neg_eq_add,neg_one_smul,sub_neg_eq_add,neg_neg,he] at h
  have hM : (1+1:ℝ) • pairSymplectic +
      -((fromRows L R)*H*(fromRows L R).transpose+(fromBlocks S S S S+pairSymplectic)) =
      pairSymplectic-(fromRows L R)*H*(fromRows L R).transpose-fromBlocks S S S S := by
    module
  rw [hM] at h
  simpa only [sub_eq_add_neg] using h

theorem det_derived_weighted_reduce_integration
    (D P C : Matrix ι ν ℝ) (H : Matrix ν ν ℝ) (S U : Matrix ι ι ℝ)
    (hP : P = U*D+C) :
    (fromBlocks (1+D*H*P.transpose) (D*H*D.transpose) (-(P*H*P.transpose+S))
      (1-P*H*D.transpose)).det =
      (fromBlocks (1+D*H*C.transpose) (D*H*D.transpose)
        (U-U.transpose-(C*H*C.transpose+S)) (1-C*H*D.transpose)).det := by
  let B := D*H*D.transpose
  let X := D*H*C.transpose
  let Y := C*H*D.transpose
  let F := C*H*C.transpose+S
  have hx : D*H*P.transpose = B*U.transpose+X := by
    rw [hP,transpose_add,transpose_mul,Matrix.mul_add]
    simp only [B,X,Matrix.mul_assoc]
  have hy : P*H*D.transpose = U*B+Y := by
    rw [hP,Matrix.add_mul,Matrix.add_mul]
    simp only [B,Y,Matrix.mul_assoc]
  have hp : P*H*P.transpose+S = U*B*U.transpose+U*X+Y*U.transpose+F := by
    rw [hP,transpose_add,transpose_mul,Matrix.add_mul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
    dsimp only [B,X,Y,F]
    simp only [Matrix.mul_assoc]
    abel
  rw [hx,hy,hp]
  let M := fromBlocks (1+(B*U.transpose+X)) B (-(U*B*U.transpose+U*X+Y*U.transpose+F))
    (1-(U*B+Y))
  let M₁ := fromBlocks (1+(B*U.transpose+X)) B (U-Y*U.transpose-F) (1-Y)
  let M₂ := fromBlocks (1+X) B (U-U.transpose-F) (1-Y)
  let A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks 1 0 U 1
  let E : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks 1 0 (-U.transpose) 1
  have hA : A*M = M₁ := by
    unfold A M M₁
    rw [fromBlocks_multiply,fromBlocks_inj]
    refine ⟨by simp,by simp,?_,?_⟩
    · simp only [Matrix.mul_add,Matrix.mul_one,Matrix.one_mul,Matrix.mul_assoc]
      abel
    · simp only [Matrix.mul_sub,Matrix.one_mul]
      abel
  have hE : M₁*E = M₂ := by
    unfold M₁ E M₂
    rw [fromBlocks_multiply,fromBlocks_inj]
    refine ⟨?_,by simp,?_,by simp⟩
    · simp only [Matrix.mul_one,Matrix.mul_neg]
      abel
    · simp only [Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_neg]
      abel
  change M.det = M₂.det
  rw [← hE,← hA,det_mul,det_mul,show A.det = 1 by simp [A],show E.det = 1 by simp [E],
    one_mul,mul_one]

theorem det_weighted_grid_isolate_bulk (B X Y Q E : Matrix ι ι ℝ) :
    let Z := E+Y*Q
    (fromBlocks (1+X) B (Q+E) (1-Y)).det =
      (fromBlocks (1-B*Q+X-B*Z) (B*Y) Z (1-Y)).det := by
  dsimp only
  let Z := E+Y*Q
  let M := fromBlocks (1+X) B (Q+E) (1-Y)
  let A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks 1 (-B) 0 1
  let C : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks 1 0 (-Q) 1
  let M₁ := fromBlocks (1+X-B*(Q+E)) (B*Y) (Q+E) (1-Y)
  let M₂ := fromBlocks (1-B*Q+X-B*Z) (B*Y) Z (1-Y)
  have hA : A*M = M₁ := by
    unfold A M M₁
    rw [fromBlocks_multiply,fromBlocks_inj]
    refine ⟨by simp [sub_eq_add_neg],?_,by simp,by simp⟩
    simp only [Matrix.one_mul,Matrix.neg_mul,Matrix.mul_sub,Matrix.mul_one]
    abel
  have hC : M₁*C = M₂ := by
    unfold M₁ C M₂
    rw [fromBlocks_multiply,fromBlocks_inj]
    refine ⟨?_,by simp,?_,by simp⟩
    · simp only [Z,Matrix.mul_add,Matrix.mul_one,Matrix.mul_neg,Matrix.mul_assoc]
      abel
    · simp only [Z,Matrix.mul_one,Matrix.mul_neg,Matrix.sub_mul,Matrix.one_mul]
      abel
  change M.det = M₂.det
  rw [← hC,← hA,det_mul,det_mul,show A.det = 1 by simp [A],show C.det = 1 by simp [C],
    one_mul,mul_one]

end KacLimitSet2611
