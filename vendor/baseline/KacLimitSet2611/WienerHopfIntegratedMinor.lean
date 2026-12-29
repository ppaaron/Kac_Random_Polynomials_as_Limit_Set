import KacLimitSet2611.IntegratedDeterminant
import KacLimitSet2611.WienerHopfFredholmSeries
import KacLimitSet2611.WienerHopfGram

/-! Exact integrated finite-kernel minors as ordered Gram principal-minor sums.
The finite-kernel Fredholm series terminates after its actual rank bound N. -/

open Matrix MeasureTheory Finset Function

namespace KacLimitSet2611

theorem integrable_scaled_sechFeature_pair (L : ℝ) (n m : ℕ) :
    Integrable (fun t => sechFeature n t*((1/Real.pi)*sechFeature m t)) (whWindowMeasure L) := by
  letI := whWindowMeasure_finite L
  have hm : Integrable (sechFeature m) (whWindowMeasure L) :=
    (memLp_sechFeature m).integrable (by norm_num)
  convert (integrable_sechFeature_mul hm n).const_mul (1/Real.pi) using 1
  ext t
  ring

theorem integral_scaled_sechFeature_pair (L : ℝ) (n m : ℕ) :
    (∫ t, sechFeature n t*((1/Real.pi)*sechFeature m t) ∂whWindowMeasure L) =
      (1/Real.pi)*inner ℝ (whFeatureL2 L n) (whFeatureL2 L m) := by
  rw [whFeatureL2_inner, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [whFeatureL2_ae L m] with t ht
  rw [ht]
  ring

theorem whSectionKernelMinor_ordered (N k : ℕ) (x : Fin k → ℝ) :
    whSectionKernelMinor N k x = ∑ p : Fin k → Fin N,
      Matrix.det (fun i j => sechFeature (p i) (x j)*((1/Real.pi)*sechFeature (p j) (x j))) := by
  let A : Matrix (Fin k) (Fin N) ℝ := fun i n => sechFeature n (x i)
  let B : Matrix (Fin N) (Fin k) ℝ := fun n j => (1/Real.pi)*sechFeature n (x j)
  have he : whSectionKernelMatrix N k x = A*B := by
    ext i j
    simp only [whSectionKernelMatrix, sechSection, Matrix.mul_apply, A, B]
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [mul_sum]
    apply sum_congr rfl
    intro n _
    ring
  change (whSectionKernelMatrix N k x).det = _
  rw [he, det_rectangular_ordered_expansion]
  apply sum_congr rfl
  intro p _
  let F : Matrix (Fin k) (Fin k) ℝ := fun i j => sechFeature (p i) (x j)
  let g : Fin k → ℝ := fun j => (1/Real.pi)*sechFeature (p j) (x j)
  change Fᵀ.det * (∏ j, g j) = Matrix.det (fun i j => F i j*g j)
  rw [Matrix.det_transpose]
  simpa only [Matrix.of_apply, mul_comm] using (Matrix.det_mul_row g F).symm

theorem whSectionFredholmCoeff_eq_ordered_gram_minors (L : ℝ) (N k : ℕ) :
    whSectionFredholmCoeff L N k =
      (∑ p : Fin k → Fin N, ((whGramMatrix L N).submatrix p p).det)/(k.factorial : ℝ) := by
  letI := whWindowMeasure_finite L
  unfold whSectionFredholmCoeff
  congr 1
  simp_rw [whSectionKernelMinor_ordered]
  rw [integral_finset_sum]
  · apply sum_congr rfl
    intro p _
    rw [show whCubeMeasure L k = Measure.pi (fun _ : Fin k => whWindowMeasure L) from rfl]
    rw [integral_columnwise_det (whWindowMeasure L)
      (fun i t => sechFeature (p i) t) (fun j t => (1/Real.pi)*sechFeature (p j) t)
      (fun i j => integrable_scaled_sechFeature_pair L (p i) (p j))]
    congr 1
    ext i j
    exact integral_scaled_sechFeature_pair L (p i) (p j)
  · intro p _
    exact integrable_columnwise_det (whWindowMeasure L)
      (fun i t => sechFeature (p i) t) (fun j t => (1/Real.pi)*sechFeature (p j) t)
      (fun i j => integrable_scaled_sechFeature_pair L (p i) (p j))

theorem whSectionFredholmCoeff_eq_zero_of_rank (L : ℝ) (N k : ℕ) (hk : N < k) :
    whSectionFredholmCoeff L N k = 0 := by
  rw [whSectionFredholmCoeff_eq_ordered_gram_minors]
  have hz : ∀ p : Fin k → Fin N, ((whGramMatrix L N).submatrix p p).det = 0 := by
    intro p
    have hni : ¬ Injective p := by
      intro hp
      have hh := Fintype.card_le_of_injective p hp
      simp only [Fintype.card_fin] at hh
      omega
    obtain ⟨i,j,he,hne⟩ := Function.not_injective_iff.mp hni
    apply Matrix.det_zero_of_row_eq hne
    ext a
    simp only [Matrix.submatrix_apply, he]
  simp only [hz, sum_const_zero, zero_div]

theorem whSectionFredholmSeries_eq_finite_sum (L q : ℝ) (N : ℕ) :
    whSectionFredholmSeries L q N = ∑ k ∈ range (N+1), q^k*whSectionFredholmCoeff L N k := by
  apply tsum_eq_sum
  intro k hk
  have hNk : N < k := by
    simp only [mem_range, not_lt] at hk
    omega
  rw [whSectionFredholmCoeff_eq_zero_of_rank L N k hNk, mul_zero]

end KacLimitSet2611
