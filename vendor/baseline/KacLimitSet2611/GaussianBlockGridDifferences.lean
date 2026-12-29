import KacLimitSet2611.GaussianBlockGridAlgebra
import KacLimitSet2611.WienerHopfDensityLipschitz

/-! Bounds for a smooth node kernel and its one- and two-cell differences. -/
open Matrix MeasureTheory Set

namespace KacLimitSet2611

theorem abs_gaussianSmoothNodeMatrix_le_one {N : ℕ} (x : Fin (N+1) → ℝ) (i j : Fin (N+1)) :
    |gaussianSmoothNodeMatrix x i j| ≤ 1 := by
  let t := Real.exp (x i-x j)
  have ht₀ : 0 ≤ Real.arctan t := Real.arctan_nonneg.mpr (Real.exp_pos _).le
  have ht₁ : Real.arctan t ≤ Real.pi/2 := (Real.arctan_lt_pi_div_two _).le
  change |(4/Real.pi)*Real.arctan t-1| ≤ 1
  apply abs_le.mpr
  refine ⟨by linarith [mul_nonneg (by positivity : 0≤4/Real.pi) ht₀],?_⟩
  have h := mul_le_mul_of_nonneg_left ht₁ (by positivity : 0≤4/Real.pi)
  have he : (4/Real.pi)*(Real.pi/2)=2 := by field_simp [Real.pi_ne_zero]; ring
  rw [he] at h
  linarith

theorem abs_cellSignMatrix_le_one {N : ℕ} (i j : Fin N) : |cellSignMatrix N i j| ≤ 1 := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [cellSignMatrix_apply,h,h.asymm]
  · simp [cellSignMatrix_apply]
  · simp [cellSignMatrix_apply,h,h.asymm]

theorem abs_blockDiagonal_cellSignMatrix_le_one {k N : ℕ} (i j : EqualBlockCells k N) :
    |(blockDiagonal fun _ : Fin k => cellSignMatrix N) i j| ≤ 1 := by
  rcases i with ⟨i,b⟩
  rcases j with ⟨j,c⟩
  by_cases h : b=c
  · subst c
    simpa using abs_cellSignMatrix_le_one i j
  · rw [blockDiagonal_apply_ne _ _ _ h,abs_zero]
    norm_num

private theorem blockGridDifference_eq_selectors (k N : ℕ) :
    blockGridDifference k N =
      nodeSelectionMatrix (Fin.succ ∘ equalBlockCellEquiv k N) -
        nodeSelectionMatrix (Fin.castSucc ∘ equalBlockCellEquiv k N) := rfl

theorem abs_blockGridDifference_mul_kernel_endpoint_le {k N : ℕ} {τ : Type*}
    (x : Fin (k*N+1) → ℝ) (hx : Monotone x) (f : τ → Fin (k*N+1))
    {δ : ℝ} (hδ : 0 ≤ δ) (hstep : ∀ i : Fin (k*N), x i.succ-x i.castSucc=δ)
    (i : EqualBlockCells k N) (b : τ) :
    |(blockGridDifference k N*gaussianSmoothNodeMatrix x*(nodeSelectionMatrix f).transpose) i b| ≤ δ := by
  let j := equalBlockCellEquiv k N i
  rw [blockGridDifference_eq_selectors,Matrix.sub_mul,Matrix.sub_mul,
    nodeSelectionMatrix_mul_kernel,nodeSelectionMatrix_mul_kernel]
  change |(gaussianOrderedSignKernel (x j.succ) (x (f b))-1) -
    (gaussianOrderedSignKernel (x j.castSucc) (x (f b))-1)| ≤ δ
  have hh := gaussianGridEndpointIncrement_bounds x hx (x (f b)) j
  rw [hstep j] at hh
  rw [show ∀ p q : ℝ, p-1-(q-1)=p-q by intros; ring,
    gaussianOrderedSignKernel_sub_eq_density_integral]
  change |gaussianGridEndpointIncrement x (x (f b)) j| ≤ δ
  rw [abs_of_nonneg hh.1]
  apply hh.2.trans
  have hpi : 2/Real.pi ≤ 1 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hpi hδ

theorem abs_blockGridDifference_mul_kernel_transpose_le {k N : ℕ}
    (x : Fin (k*N+1) → ℝ) (hx : Monotone x) {δ : ℝ}
    (hδ : 0 ≤ δ) (hstep : ∀ i : Fin (k*N), x i.succ-x i.castSucc=δ)
    (i j : EqualBlockCells k N) :
    |(blockGridDifference k N*gaussianSmoothNodeMatrix x*(blockGridDifference k N).transpose) i j| ≤
      δ^2 := by
  let e := equalBlockCellEquiv k N
  let a := x (e i).castSucc
  let b := x (e i).succ
  let l := x (e j).castSucc
  let r := x (e j).succ
  have hab : a ≤ b := hx (Fin.le_def.mpr (Nat.le_succ _))
  have hba : b-a=δ := hstep (e i)
  have hrl : r-l=δ := hstep (e j)
  simp only [blockGridDifference_eq_selectors,transpose_sub,Matrix.sub_mul,Matrix.mul_sub,
    nodeSelectionMatrix_mul_kernel]
  change |((gaussianOrderedSignKernel b r-1)-(gaussianOrderedSignKernel a r-1)) -
    ((gaussianOrderedSignKernel b l-1)-(gaussianOrderedSignKernel a l-1))| ≤ δ^2
  rw [show ∀ p q v w : ℝ, (p-1-(q-1))-(v-1-(w-1))=(p-q)-(v-w) by intros; ring,
    gaussianOrderedSignKernel_sub_eq_density_integral,
    gaussianOrderedSignKernel_sub_eq_density_integral,← mul_sub]
  have hc (y : ℝ) : Continuous (fun t : ℝ => whDensity (t-y)) :=
    continuous_whDensity.comp (continuous_id.sub continuous_const)
  rw [← intervalIntegral.integral_sub (hc r |>.intervalIntegrable _ _)
    (hc l |>.intervalIntegrable _ _),abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have he (t : ℝ) : ‖whDensity (t-r)-whDensity (t-l)‖ ≤ (1/Real.pi)*δ := by
    rw [Real.norm_eq_abs]
    apply (abs_whDensity_sub_le _ _).trans_eq
    rw [show t-r-(t-l)=-(r-l) by ring,abs_neg,hrl,abs_of_nonneg hδ]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (fun t _ => he t)
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab),hba] at h
  calc
    _ ≤ 2*((1/Real.pi)*δ*δ) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = (2/Real.pi)*δ^2 := by ring
    _ ≤ δ^2 := by
      have hpi : 2/Real.pi ≤ 1 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hpi (sq_nonneg δ)

end KacLimitSet2611
