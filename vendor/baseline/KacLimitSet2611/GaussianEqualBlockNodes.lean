import KacLimitSet2611.GaussianBlockGridAlgebra
import KacLimitSet2611.WeightedBulkCoercivity

/-! The uniform grid for equal intervals, with an independent refinement
parameter shared by all intervals. -/
open Matrix Filter MeasureTheory
open scoped BigOperators Topology

namespace KacLimitSet2611

noncomputable def blockGridStart (L : ℝ) (k : ℕ) (b : Fin k) : ℝ :=
  (b.val:ℝ)*(L/k)

noncomputable def equalBlockUniformNodes (L : ℝ) (k n : ℕ) (j : Fin (k*(n+1)+1)) : ℝ :=
  (j.val:ℝ)*gaussianGridStep 0 (L/k) n

theorem equalBlockUniform_step_mul_cells {k : ℕ} (hk : 0<k) (L : ℝ) (n : ℕ) :
    gaussianGridStep 0 (L/k) n*((k*(n+1):ℕ):ℝ)=L := by
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm (k:ℝ),←mul_assoc,
    gaussianGridStep_mul_cells,div_mul_cancel₀ _ (by exact_mod_cast hk.ne')]

theorem equalBlockUniformNodes_mono {L : ℝ} (hL : 0<L) {k : ℕ} (hk : 0<k) (n : ℕ) :
    Monotone (equalBlockUniformNodes L k n) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Fin.le_def.mp hij))
    (gaussianGridStep_pos (div_pos hL (Nat.cast_pos.mpr hk)) n).le

theorem equalBlockUniformNodes_succ_sub (L : ℝ) (k n : ℕ) (i : Fin (k*(n+1))) :
    equalBlockUniformNodes L k n i.succ-equalBlockUniformNodes L k n i.castSucc =
      gaussianGridStep 0 (L/k) n := by
  simp only [equalBlockUniformNodes,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
  ring

theorem equalBlockUniformNodes_eq_shift (L : ℝ) (k n : ℕ) (j : Fin (n+2)) (b : Fin k) :
    equalBlockUniformNodes L k n (equalBlockNode k (n+1) (j,b)) =
      blockGridStart L k b+gaussianUniformNodes (L/k) n j := by
  change ((j.val+(n+1)*b.val:ℕ):ℝ)*gaussianGridStep 0 (L/k) n = _
  simp only [blockGridStart,gaussianUniformNodes,gaussianGridPoint,zero_add,
    Nat.cast_add,Nat.cast_mul,Nat.cast_one,add_mul]
  calc
    _ = (b.val:ℝ)*(gaussianGridStep 0 (L/k) n*((n:ℝ)+1)) +
          (j.val:ℝ)*gaussianGridStep 0 (L/k) n := by ring
    _ = _ := by rw [gaussianGridStep_mul_cells]

private theorem integral_whDensity_shift (u a b y : ℝ) :
    (∫ t in (u+a)..(u+b), whDensity (t-(u+y))) = ∫ t in a..b, whDensity (t-y) := by
  have h := intervalIntegral.integral_comp_add_right (fun t => whDensity (t-(u+y))) u
    (a := a) (b := b)
  simpa only [add_comm a u,add_comm b u,show ∀ t : ℝ, t+u-(u+y)=t-y by intro t; ring] using h.symm

theorem equalBlockUniform_scalar_diagonal {L : ℝ} {k n : ℕ} (b : Fin k) :
    let e := equalBlockCellEquiv k (n+1)
    let T := (gaussianDiscreteWienerHopfMatrix (equalBlockUniformNodes L k n)).submatrix e e
    T.submatrix (fun i => (i,b)) (fun i => (i,b)) =
      gaussianDiscreteWienerHopfMatrix (gaussianUniformNodes (L/k) n) := by
  dsimp only
  ext i j
  change gaussianDiscreteWienerHopfMatrix (equalBlockUniformNodes L k n)
    (equalBlockCellEquiv k (n+1) (i,b)) (equalBlockCellEquiv k (n+1) (j,b)) = _
  simp only [gaussianDiscreteWienerHopfMatrix_apply,← equalBlockNode_castSucc,
    ← equalBlockNode_succ,equalBlockUniformNodes_eq_shift,integral_whDensity_shift]

theorem gaussianDiscreteWienerHopfMatrix_uniform_quadratic {N : ℕ} (hN : 0<N)
    {L : ℝ} (hL : 0<L) (x : Fin (N+1) → ℝ) (hx : ∀ i, x i=(i.val:ℝ)*(L/N)) :
    (gaussianDiscreteWienerHopfMatrix x).IsHermitian ∧
    ∀ v : Fin N → ℝ, -(L*(L/N)/Real.pi)*(euclideanVectorNorm v)^2 ≤
      v ⬝ᵥ gaussianDiscreteWienerHopfMatrix x *ᵥ v := by
  cases N with
  | zero => omega
  | succ m =>
    have he : x = gaussianUniformNodes L m := by
      funext i
      rw [hx]
      simp [gaussianUniformNodes,gaussianGridPoint,gaussianGridStep]
    subst x
    have hA := gaussianDiscreteWienerHopfMatrix_uniform_hermitian L m
    refine ⟨hA,?_⟩
    intro v
    have hb := quadratic_lower_of_eigenvalues _ hA
      (fun i => (gaussianGrid_eigenvalues_bounds hL m i).1) v
    simpa only [gaussianGridStep,sub_zero,Nat.cast_succ] using hb

theorem matrix_submatrix_equiv_quadratic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (e : κ ≃ ι) (v : κ → ℝ) :
    v ⬝ᵥ (A.submatrix e e) *ᵥ v = (v ∘ e.symm) ⬝ᵥ A *ᵥ (v ∘ e.symm) := by
  rw [submatrix_mulVec_equiv]
  classical
  simp only [dotProduct,Function.comp_apply]
  rw [← e.sum_comp (fun i => v (e.symm i)*(A *ᵥ (v ∘ e.symm)) i)]
  simp only [Equiv.symm_apply_apply]

theorem euclideanVectorNorm_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (v : κ → ℝ) :
    euclideanVectorNorm (v ∘ e.symm) = euclideanVectorNorm v := by
  apply (sq_eq_sq₀ (euclideanVectorNorm_nonneg _) (euclideanVectorNorm_nonneg _)).mp
  simp only [euclideanVectorNorm_sq,Function.comp_apply]
  rw [← e.sum_comp (fun i => (v (e.symm i))^2)]
  simp only [Equiv.symm_apply_apply]

theorem equalBlockUniform_scalar_quadratic {L : ℝ} (hL : 0<L) {k : ℕ} (hk : 0<k) (n : ℕ) :
    let e := equalBlockCellEquiv k (n+1)
    let T := (gaussianDiscreteWienerHopfMatrix (equalBlockUniformNodes L k n)).submatrix e e
    T.IsHermitian ∧ ∀ v : EqualBlockCells k (n+1) → ℝ,
      -(L*gaussianGridStep 0 (L/k) n/Real.pi)*(euclideanVectorNorm v)^2 ≤ v ⬝ᵥ T *ᵥ v := by
  dsimp only
  let e := equalBlockCellEquiv k (n+1)
  let x := equalBlockUniformNodes L k n
  let δ := gaussianGridStep 0 (L/k) n
  have hN : 0<k*(n+1) := Nat.mul_pos hk (Nat.succ_pos _)
  have hδ : δ=L/((k*(n+1):ℕ):ℝ) :=
    (eq_div_iff (by exact_mod_cast hN.ne')).mpr (equalBlockUniform_step_mul_cells hk L n)
  have hx (i : Fin (k*(n+1)+1)) : x i=(i.val:ℝ)*(L/((k*(n+1):ℕ):ℝ)) :=
    congrArg ((i.val:ℝ)* ·) hδ
  obtain ⟨hA,hQ⟩ := gaussianDiscreteWienerHopfMatrix_uniform_quadratic hN hL x hx
  refine ⟨hA.submatrix e,?_⟩
  intro v
  have h := hQ (v ∘ e.symm)
  rw [←hδ,euclideanVectorNorm_comp_equiv,←matrix_submatrix_equiv_quadratic] at h
  exact h

end KacLimitSet2611
