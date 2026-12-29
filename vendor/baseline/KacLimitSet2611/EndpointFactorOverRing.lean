import Mathlib

/-! The finite endpoint elimination over a commutative ring. The scalar
parameter can therefore be taken in the complex plane. -/
open Matrix
open scoped Matrix

namespace KacLimitSet2611
namespace EndpointFactor

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

def updateU₁ (p : R) (g h : ι → R) : Matrix ι (Fin 2) R :=
  Matrix.of fun i j => if j = 0 then -p^2*g i-p*(p-1)*h i else -p^2*(h i-g i)

def updateU₂ (p : R) : Matrix ι (Fin 2) R :=
  Matrix.of fun _ j => if j = 0 then 0 else -p

def updateV₁ (p : R) (g : ι → R) (S : Matrix ι ι R) : Matrix (Fin 2) ι R :=
  Matrix.of fun j i => if j = 0 then 1 else -(p-1)*(g ᵥ* S) i

def updateV₂ (g : ι → R) : Matrix (Fin 2) ι R :=
  Matrix.of fun j i => if j = 0 then 0 else g i

private theorem det_block_add_rank_two (A : Matrix ι ι R) (hA : IsUnit A.det)
    (U₁ U₂ : Matrix ι (Fin 2) R) (V₁ V₂ : Matrix (Fin 2) ι R) :
    (fromBlocks A 0 0 (1 : Matrix ι ι R) + (fromRows U₁ U₂)*(fromCols V₁ V₂)).det =
      A.det * (1+V₁*A⁻¹*U₁+V₂*U₂).det := by
  let F := fromBlocks A 0 0 (1 : Matrix ι ι R)
  let U := fromRows (A⁻¹*U₁) U₂
  let V := fromCols V₁ V₂
  have hF : F*U = fromRows U₁ U₂ := by
    simp [F, U, fromBlocks_mul_fromRows, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA]
  have hM : F+(fromRows U₁ U₂)*V = F*(1+U*V) := by
    rw [Matrix.mul_add, mul_one, ← Matrix.mul_assoc, hF]
  change (F+(fromRows U₁ U₂)*V).det = _
  rw [hM, det_mul, det_one_add_mul_comm]
  have hVU : V*U = V₁*A⁻¹*U₁+V₂*U₂ := by
    simp only [V,U,fromCols_mul_fromRows,Matrix.mul_assoc]
  rw [hVU]
  simp [F,← add_assoc]

private theorem det_isolate (p : R) (B X Y Q : Matrix ι ι R) :
    (fromBlocks (1-p • X) (-(p • B)) Q (1-p • Y)).det =
      (fromBlocks (1-p • X+p • (B*Q)+p^2 • (B*Y*Q)) (-(p^2 • (B*Y)))
        (p • (Y*Q)) (1-p • Y)).det := by
  let M := fromBlocks (1-p • X) (-(p • B)) Q (1-p • Y)
  let M₁ := fromBlocks (1-p • X+p • (B*Q)) (-(p^2 • (B*Y))) Q (1-p • Y)
  let M₂ := fromBlocks (1-p • X+p • (B*Q)+p^2 • (B*Y*Q)) (-(p^2 • (B*Y)))
    (p • (Y*Q)) (1-p • Y)
  let X₁ : Matrix (ι ⊕ ι) (ι ⊕ ι) R := fromBlocks 1 (p • B) 0 1
  let X₂ : Matrix (ι ⊕ ι) (ι ⊕ ι) R := fromBlocks 1 0 (-Q) 1
  have hl : X₁*M = M₁ := by
    unfold X₁ M M₁
    rw [fromBlocks_multiply, fromBlocks_inj]
    refine ⟨by simp,?_,by simp,by simp⟩
    simp only [one_mul,mul_sub,mul_one,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    module
  have hr : M₁*X₂ = M₂ := by
    unfold M₁ X₂ M₂
    rw [fromBlocks_multiply, fromBlocks_inj]
    refine ⟨by simp,by simp,?_,by simp⟩
    simp only [mul_one,mul_neg,sub_mul,one_mul,Matrix.smul_mul]
    module
  change M.det = M₂.det
  rw [← hr,← hl,det_mul,det_mul,show X₁.det = 1 by simp [X₁],
    show X₂.det = 1 by simp [X₂],one_mul,mul_one]

theorem det_reduced_endpoint (p : R) (B S T : Matrix ι ι R) (g h : ι → R)
    (hBS : B*S = (4:R) • T-vecMulVec (g+h) (fun _ => 1))
    (hBe : B *ᵥ (fun _ => 1) = h-g)
    (hR : IsUnit (1+(4*p*(p-1)) • T).det) :
    (fromBlocks (1-p • vecMulVec g (fun _ => 1)) (-(p • B)) ((p-1) • S)
      (1-p • vecMulVec (fun _ => 1) g)).det =
      (1+(4*p*(p-1)) • T).det *
        (1+updateV₁ p g S*(1+(4*p*(p-1)) • T)⁻¹*updateU₁ p g h+updateV₂ g*updateU₂ p).det := by
  let e (i : ι) := (1:R)
  let Q := (p-1) • S
  let X := vecMulVec g e
  let Y := vecMulVec e g
  let A : Matrix ι ι R := 1+(4*p*(p-1)) • T
  have hBQ : B*Q = (p-1) • ((4:R) • T-vecMulVec (g+h) e) := by
    dsimp only [Q]
    rw [Matrix.mul_smul,hBS]
  have hBY : B*Y = vecMulVec (h-g) g := by
    dsimp only [Y]
    rw [mul_vecMulVec,hBe]
  have hYQ : Y*Q = (p-1) • vecMulVec e (g ᵥ* S) := by
    simp only [Y,Q,Matrix.mul_smul,vecMulVec_mul]
  have hBYQ : B*Y*Q = (p-1) • vecMulVec (h-g) (g ᵥ* S) := by
    simp only [hBY,Q,Matrix.mul_smul,vecMulVec_mul]
  let U₁ := updateU₁ p g h
  let U₂ := updateU₂ (ι := ι) p
  let V₁ := updateV₁ p g S
  let V₂ := updateV₂ g
  have hM : fromBlocks (1-p • X+p • (B*Q)+p^2 • (B*Y*Q)) (-(p^2 • (B*Y)))
      (p • (Y*Q)) (1-p • Y) =
      fromBlocks A 0 0 1+(fromRows U₁ U₂)*(fromCols V₁ V₂) := by
    rw [hBQ,hBYQ,hBY,hYQ,fromRows_mul_fromCols,fromBlocks_add,fromBlocks_inj]
    refine ⟨?_,?_,?_,?_⟩
    all_goals
      ext i j
      simp [X,Y,A,e,U₁,U₂,V₁,V₂,updateU₁,updateU₂,updateV₁,updateV₂,
        add_apply,sub_apply,neg_apply,smul_apply,smul_eq_mul,vecMulVec_apply,Matrix.mul_apply,
        Fin.sum_univ_two]
      try ring
  change (fromBlocks (1-p • X) (-(p • B)) Q (1-p • Y)).det = _
  rw [det_isolate,hM,det_block_add_rank_two A hR U₁ U₂ V₁ V₂]
  rfl

end EndpointFactor
end KacLimitSet2611
