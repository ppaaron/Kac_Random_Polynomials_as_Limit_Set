import KacLimitSet2611.GaussianGridKernelBlocks
import KacLimitSet2611.WienerHopfDensity

/-! The scalar matrix after discrete integration is an averaged Wiener–Hopf
kernel. The remaining columns are the two endpoint increments. -/

open MeasureTheory Matrix

namespace KacLimitSet2611

theorem gaussianOrderedSignKernel_sub_eq_density_integral (a b y : ℝ) :
    gaussianOrderedSignKernel b y-gaussianOrderedSignKernel a y =
      2 * ∫ t in a..b, whDensity (t-y) := by
  have h (t : ℝ) : HasDerivAt (fun u => gaussianOrderedSignKernel u y)
      (2*whDensity (t-y)) t := by
    convert hasDerivAt_gaussianOrderedSignKernel t y using 1
    rw [sechCovariance_comm]
    unfold whDensity sechCovariance
    ring
  have hc : Continuous (fun t : ℝ => 2*whDensity (t-y)) :=
    (continuous_whDensity.comp (continuous_id.sub continuous_const)).const_mul _
  rw [← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    (hc.intervalIntegrable a b)).symm

noncomputable def gaussianDiscreteWienerHopfMatrix {N : ℕ} (x : Fin (N+1) → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (1/2:ℝ) • (cellDifferenceMatrix N * gaussianSmoothNodeMatrix x * (cellAverageMatrix N).transpose)

theorem gaussianDiscreteWienerHopfMatrix_apply {N : ℕ} (x : Fin (N+1) → ℝ) (i j : Fin N) :
    gaussianDiscreteWienerHopfMatrix x i j =
      1/2*((∫ t in x i.castSucc..x i.succ, whDensity (t-x j.castSucc)) +
        ∫ t in x i.castSucc..x i.succ, whDensity (t-x j.succ)) := by
  simp only [gaussianDiscreteWienerHopfMatrix, cellDifferenceMatrix_eq_selection,
    cellAverageMatrix_eq_selection, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.mul_smul, Matrix.mul_add, Matrix.sub_mul, nodeSelectionMatrix_mul_kernel, submatrix_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [gaussianSmoothNodeMatrix, Matrix.of_apply]
  rw [show gaussianOrderedSignKernel (x i.succ) (x j.castSucc)-1-
      (gaussianOrderedSignKernel (x i.castSucc) (x j.castSucc)-1) =
      gaussianOrderedSignKernel (x i.succ) (x j.castSucc) -
        gaussianOrderedSignKernel (x i.castSucc) (x j.castSucc) from by ring,
    show gaussianOrderedSignKernel (x i.succ) (x j.succ)-1-
      (gaussianOrderedSignKernel (x i.castSucc) (x j.succ)-1) =
      gaussianOrderedSignKernel (x i.succ) (x j.succ) -
        gaussianOrderedSignKernel (x i.castSucc) (x j.succ) from by ring,
    gaussianOrderedSignKernel_sub_eq_density_integral, gaussianOrderedSignKernel_sub_eq_density_integral]
  ring

noncomputable def gaussianGridEndpointIncrement {N : ℕ} (x : Fin (N+1) → ℝ)
    (y : ℝ) (i : Fin N) : ℝ :=
  2 * ∫ t in x i.castSucc..x i.succ, whDensity (t-y)

theorem gaussianGridEndpointIncrement_bounds {N : ℕ} (x : Fin (N+1) → ℝ)
    (hx : Monotone x) (y : ℝ) (i : Fin N) :
    0 ≤ gaussianGridEndpointIncrement x y i ∧
      gaussianGridEndpointIncrement x y i ≤ (2/Real.pi)*(x i.succ-x i.castSucc) := by
  have hle : x i.castSucc ≤ x i.succ := hx (Fin.le_def.mpr (Nat.le_succ _))
  have hc : Continuous (fun t : ℝ => whDensity (t-y)) :=
    continuous_whDensity.comp (continuous_id.sub continuous_const)
  have hp := intervalIntegral.integral_nonneg (μ := volume) hle (fun t _ => (whDensity_pos (t-y)).le)
  have hb : (∫ t in x i.castSucc..x i.succ, whDensity (t-y)) ≤
      ∫ _ : ℝ in x i.castSucc..x i.succ, 1/Real.pi :=
    intervalIntegral.integral_mono_on hle (hc.intervalIntegrable _ _) (intervalIntegrable_const)
      (fun t _ => whDensity_le (t-y))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hb
  have h := mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ 2 by norm_num)
  constructor
  · exact mul_nonneg (by norm_num) hp
  · unfold gaussianGridEndpointIncrement
    linarith [show 2*((x i.succ-x i.castSucc)*(1/Real.pi)) = (2/Real.pi)*(x i.succ-x i.castSucc) by ring]

theorem gaussianGridEndpointIncrement_eq_column {N : ℕ} (x : Fin (N+1) → ℝ) (j : Fin (N+1)) :
    cellDifferenceMatrix N * gaussianSmoothNodeMatrix x *
      (nodeSelectionMatrix (fun _ : Fin N => j)).transpose =
      Matrix.vecMulVec (gaussianGridEndpointIncrement x (x j)) (fun _ => 1) := by
  ext i l
  simp only [cellDifferenceMatrix_eq_selection, Matrix.sub_mul, nodeSelectionMatrix_mul_kernel,
    submatrix_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, mul_one,
    gaussianSmoothNodeMatrix, Matrix.of_apply, gaussianGridEndpointIncrement]
  rw [← gaussianOrderedSignKernel_sub_eq_density_integral]
  ring

end KacLimitSet2611
