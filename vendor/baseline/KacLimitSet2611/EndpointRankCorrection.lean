import KacLimitSet2611.BlockRankFactor
import KacLimitSet2611.DerivedKernelBlockReduction

/-! The finite endpoint correction has two columns. Its contribution is a
two-dimensional determinant multiplying the scalar bulk determinant. -/

open Matrix
open scoped Matrix

namespace KacLimitSet2611

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def endpointUpdateU₁ (p : ℝ) (g h : ι → ℝ) : Matrix ι (Fin 2) ℝ :=
  Matrix.of fun i j => if j = 0 then -p^2*g i-p*(p-1)*h i else -p^2*(h i-g i)

def endpointUpdateU₂ (p : ℝ) : Matrix ι (Fin 2) ℝ :=
  Matrix.of fun _ j => if j = 0 then 0 else -p

noncomputable def endpointUpdateV₁ (p : ℝ) (g : ι → ℝ) (S : Matrix ι ι ℝ) : Matrix (Fin 2) ι ℝ :=
  Matrix.of fun j i => if j = 0 then 1 else -(p-1)*(g ᵥ* S) i

def endpointUpdateV₂ (g : ι → ℝ) : Matrix (Fin 2) ι ℝ :=
  Matrix.of fun j i => if j = 0 then 0 else g i

theorem det_reduced_endpoint_rank_two (p : ℝ) (B S T : Matrix ι ι ℝ) (g h : ι → ℝ)
    (hBS : B*S = (4:ℝ) • T-vecMulVec (g+h) (fun _ => 1))
    (hBe : B *ᵥ (fun _ => 1) = h-g)
    (hR : IsUnit (1+(4*p*(p-1)) • T).det) :
    (fromBlocks (1-p • vecMulVec g (fun _ => 1)) (-(p • B)) ((p-1) • S)
      (1-p • vecMulVec (fun _ => 1) g)).det =
      (1+(4*p*(p-1)) • T).det *
        (1+endpointUpdateV₁ p g S * (1+(4*p*(p-1)) • T)⁻¹ * endpointUpdateU₁ p g h +
          endpointUpdateV₂ g * endpointUpdateU₂ p).det := by
  let e (i : ι) : ℝ := 1
  let Q := (p-1) • S
  let X := vecMulVec g e
  let Y := vecMulVec e g
  let R : Matrix ι ι ℝ := 1+(4*p*(p-1)) • T
  have hBQ : B*Q = (p-1) • ((4:ℝ) • T-vecMulVec (g+h) e) := by
    dsimp only [Q]
    rw [Matrix.mul_smul, hBS]
  have hBY : B*Y = vecMulVec (h-g) g := by
    dsimp only [Y]
    rw [mul_vecMulVec, hBe]
  have hYQ : Y*Q = (p-1) • vecMulVec e (g ᵥ* S) := by
    simp only [Y, Q, Matrix.mul_smul, vecMulVec_mul]
  have hBYQ : B*Y*Q = (p-1) • vecMulVec (h-g) (g ᵥ* S) := by
    simp only [hBY, Q, Matrix.mul_smul, vecMulVec_mul]
  let U₁ := endpointUpdateU₁ p g h
  let U₂ := endpointUpdateU₂ (ι := ι) p
  let V₁ := endpointUpdateV₁ p g S
  let V₂ := endpointUpdateV₂ g
  have hM : fromBlocks (1-p • X+p • (B*Q)+p^2 • (B*Y*Q)) (-(p^2 • (B*Y)))
      (p • (Y*Q)) (1-p • Y) =
      fromBlocks R 0 0 1 + (fromRows U₁ U₂)*(fromCols V₁ V₂) := by
    rw [hBQ, hBYQ, hBY, hYQ, fromRows_mul_fromCols, fromBlocks_add, fromBlocks_inj]
    refine ⟨?_,?_,?_,?_⟩
    all_goals
      ext i j
      simp [X,Y,R,e, U₁,U₂,V₁,V₂, endpointUpdateU₁, endpointUpdateU₂, endpointUpdateV₁,
        endpointUpdateV₂, add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul,
        vecMulVec_apply, Matrix.mul_apply, Fin.sum_univ_two]
      try ring
  change (fromBlocks (1-p • X) (-(p • B)) Q (1-p • Y)).det = _
  rw [derivedKernel_det_isolate_endpoints, hM, det_block_diag_add_low_rank R hR U₁ U₂ V₁ V₂]
  rfl

end KacLimitSet2611
