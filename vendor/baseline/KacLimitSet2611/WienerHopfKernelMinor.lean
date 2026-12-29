import KacLimitSet2611.PositiveDeterminantBound
import KacLimitSet2611.WienerHopfRate

/-! Actual all-order kernel minors, their positivity, and a uniform Hadamard bound. -/

open Matrix MeasureTheory Filter Finset
open scoped Topology

namespace KacLimitSet2611

noncomputable def whKernelMatrix (k : ℕ) (x : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => whDensity (x i-x j)

noncomputable def whSectionKernelMatrix (N k : ℕ) (x : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => (1/Real.pi)*sechSection N (x i) (x j)

noncomputable def whKernelMinor (k : ℕ) (x : Fin k → ℝ) : ℝ := (whKernelMatrix k x).det

noncomputable def whSectionKernelMinor (N k : ℕ) (x : Fin k → ℝ) : ℝ :=
  (whSectionKernelMatrix N k x).det

theorem whSectionKernelMatrix_posSemidef (N k : ℕ) (x : Fin k → ℝ) :
    (whSectionKernelMatrix N k x).PosSemidef := by
  let v : Fin k → EuclideanSpace ℝ (Fin N) :=
    fun i => WithLp.toLp 2 (fun n => sechFeature n (x i))
  have he : whSectionKernelMatrix N k x = (1/Real.pi) • Matrix.gram ℝ v := by
    ext i j
    simp only [whSectionKernelMatrix, Matrix.smul_apply, smul_eq_mul, Matrix.gram_apply]
    congr 1
    change sechSection N (x i) (x j) = ∑ n : Fin N, sechFeature n (x j)*sechFeature n (x i)
    simpa only [sechSection, mul_comm] using
      (Fin.sum_univ_eq_sum_range (fun n => sechFeature n (x i)*sechFeature n (x j)) N).symm
  rw [he]
  exact (Matrix.posSemidef_gram ℝ v).smul (by positivity)

theorem tendsto_whSectionKernelMatrix (k : ℕ) (x : Fin k → ℝ) :
    Tendsto (fun N => whSectionKernelMatrix N k x) atTop (𝓝 (whKernelMatrix k x)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact (tendsto_sechSection (x i) (x j)).const_mul (1/Real.pi)

theorem whKernelMatrix_posSemidef (k : ℕ) (x : Fin k → ℝ) :
    (whKernelMatrix k x).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp [whKernelMatrix, Matrix.conjTranspose_apply, whDensity_sub_comm]
  · intro v
    have hc : Continuous (fun A : Matrix (Fin k) (Fin k) ℝ => star v ⬝ᵥ A *ᵥ v) := by fun_prop
    apply ge_of_tendsto ((hc.tendsto _).comp (tendsto_whSectionKernelMatrix k x))
    exact Eventually.of_forall (fun N => (whSectionKernelMatrix_posSemidef N k x).dotProduct_mulVec_nonneg v)

theorem whSectionKernelMinor_bounds (N k : ℕ) (x : Fin k → ℝ) :
    0 ≤ whSectionKernelMinor N k x ∧ whSectionKernelMinor N k x ≤ (1/Real.pi)^k := by
  apply posSemidef_det_bounds_of_diag_le k _ (whSectionKernelMatrix_posSemidef N k x)
  intro i
  simpa only [whSectionKernelMatrix, mul_one] using mul_le_mul_of_nonneg_left
    (sechSection_diag_le_one N (x i)) (show 0 ≤ 1/Real.pi by positivity)

theorem whKernelMinor_bounds (k : ℕ) (x : Fin k → ℝ) :
    0 ≤ whKernelMinor k x ∧ whKernelMinor k x ≤ (1/Real.pi)^k := by
  apply posSemidef_det_bounds_of_diag_le k _ (whKernelMatrix_posSemidef k x)
  intro i
  simp [whKernelMatrix, whDensity]

theorem continuous_whKernelMinor (k : ℕ) : Continuous (whKernelMinor k) := by
  apply Continuous.matrix_det
  exact continuous_pi (fun i => continuous_pi (fun j =>
    continuous_whDensity.comp ((continuous_apply i).sub (continuous_apply j))))

theorem continuous_whSectionKernelMinor (N k : ℕ) : Continuous (whSectionKernelMinor N k) := by
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun x : Fin k → ℝ => (1/Real.pi)*sechSection N (x i) (x j))
  apply continuous_const.mul
  unfold sechSection
  exact continuous_finset_sum _ (fun n _ =>
    ((continuous_sechFeature n).comp (continuous_apply i)).mul
      ((continuous_sechFeature n).comp (continuous_apply j)))

theorem tendsto_whSectionKernelMinor (k : ℕ) (x : Fin k → ℝ) :
    Tendsto (fun N => whSectionKernelMinor N k x) atTop (𝓝 (whKernelMinor k x)) := by
  have hc : Continuous (fun A : Matrix (Fin k) (Fin k) ℝ => A.det) := continuous_id.matrix_det
  exact (hc.tendsto _).comp (tendsto_whSectionKernelMatrix k x)

end KacLimitSet2611
