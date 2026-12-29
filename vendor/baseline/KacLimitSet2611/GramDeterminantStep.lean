import Mathlib

/-! One-vector determinant bounds for arbitrary finite Gram matrices.
The bounds come from the exact Schur complement, including singular Gram families. -/

open Matrix InnerProductSpace

namespace KacLimitSet2611

theorem det_positive_block_step_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (B : Matrix ι (Fin 1) ℝ) (d : ℝ)
    (hA : A.PosDef)
    (hblock : (fromBlocks A B Bᴴ (fun _ _ => d)).PosSemidef) :
    A.det ≤ (fromBlocks A B Bᴴ (fun _ _ => 1+d)).det ∧
    (fromBlocks A B Bᴴ (fun _ _ => 1+d)).det ≤ A.det*(1+d) := by
  letI := hA.isUnit.invertible
  have hs := ((Matrix.PosDef.fromBlocks₁₁ B (fun _ _ => d) hA).mp hblock).diag_nonneg
    (i := (0 : Fin 1))
  have hc := (hA.inv.posSemidef.conjTranspose_mul_mul_same B).diag_nonneg
    (i := (0 : Fin 1))
  have hd : (fromBlocks A B Bᴴ (fun _ _ => 1+d)).det =
      A.det*(1+d-(Bᴴ*A⁻¹*B) 0 0) := by
    rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv,
      det_unique (n := Fin 1)]
    rfl
  change 0 ≤ d-(Bᴴ*A⁻¹*B) 0 0 at hs
  rw [hd]
  constructor <;> nlinarith [hA.det_pos]

theorem gram_shift_posDef {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]
    (u : ι → E) (c : ℝ) (hc : 0 ≤ c) :
    (1+c • Matrix.gram ℝ u).PosDef :=
  Matrix.PosDef.one.add_posSemidef ((Matrix.posSemidef_gram ℝ u).smul hc)

theorem gram_det_append_bounds {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]
    (u : ι → E) (w : E) (c : ℝ) (hc : 0 ≤ c) :
    (1+c • Matrix.gram ℝ u).det ≤
        (1+c • Matrix.gram ℝ (Sum.elim u (fun _ : Fin 1 => w))).det ∧
    (1+c • Matrix.gram ℝ (Sum.elim u (fun _ : Fin 1 => w))).det ≤
        (1+c • Matrix.gram ℝ u).det*(1+c*‖w‖^2) := by
  let A : Matrix ι ι ℝ := 1+c • Matrix.gram ℝ u
  let B : Matrix ι (Fin 1) ℝ := fun i _ => c*inner ℝ (u i) w
  have hp : (Matrix.diagonal (Sum.elim (fun _ : ι => (1:ℝ)) (fun _ : Fin 1 => 0))).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => by cases i <;> norm_num)
  have hb : (fromBlocks A B Bᴴ (fun _ _ => c*‖w‖^2)).PosSemidef := by
    convert ((Matrix.posSemidef_gram ℝ (Sum.elim u (fun _ : Fin 1 => w))).smul hc).add hp using 1
    ext i j
    cases i <;> cases j <;>
      simp [A, B, Matrix.gram_apply, Matrix.diagonal, Matrix.one_apply,
        real_inner_comm, add_comm]
  have he : (1+c • Matrix.gram ℝ (Sum.elim u (fun _ : Fin 1 => w))) =
      fromBlocks A B Bᴴ (fun _ _ => 1+c*‖w‖^2) := by
    ext i j
    cases i <;> cases j <;>
      simp [A, B, Matrix.gram_apply, Matrix.one_apply,
        real_inner_comm]
    exact Subsingleton.elim _ _
  rw [he]
  exact det_positive_block_step_bounds A B _ (gram_shift_posDef u c hc) hb

end KacLimitSet2611
