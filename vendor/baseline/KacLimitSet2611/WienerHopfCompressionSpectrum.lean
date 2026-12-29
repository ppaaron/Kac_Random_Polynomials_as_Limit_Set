import KacLimitSet2611.WienerHopfFiniteRankDet

/-! Spectral data of the actual finite-rank compression, with every eigenvalue in [0,1].
The index set has the true dimension of the feature span, which need not equal N. -/

open MeasureTheory InnerProductSpace Finset

namespace KacLimitSet2611

theorem whFeatureCompression_isSymmetric (L : ℝ) (N : ℕ) :
    (whFeatureCompression L N).IsSymmetric := by
  intro f g
  change inner ℝ ((whFeatureCompression L N f : whFeatureSpan L N) : Lp ℝ 2 (whWindowMeasure L))
      (g : Lp ℝ 2 (whWindowMeasure L)) =
    inner ℝ (f : Lp ℝ 2 (whWindowMeasure L))
      ((whFeatureCompression L N g : whFeatureSpan L N) : Lp ℝ 2 (whWindowMeasure L))
  rw [whFeatureCompression_coe, whFeatureCompression_coe]
  exact (whFeatureSection_isPositive L N).isSymmetric f g

theorem whFeatureCompression_energy_bounds (L : ℝ) (N : ℕ) (f : whFeatureSpan L N) :
    0 ≤ inner ℝ (whFeatureCompression L N f) f ∧
      inner ℝ (whFeatureCompression L N f) f ≤ ‖f‖^2 := by
  change 0 ≤ inner ℝ ((whFeatureCompression L N f : whFeatureSpan L N) : Lp ℝ 2 (whWindowMeasure L))
      (f : Lp ℝ 2 (whWindowMeasure L)) ∧ _
  rw [whFeatureCompression_coe]
  refine ⟨(whFeatureSection_isPositive L N).inner_nonneg_left f, ?_⟩
  have hr := (whFeatureSection_remainder_isPositive L N).inner_nonneg_left
    (f : Lp ℝ 2 (whWindowMeasure L))
  simp only [ContinuousLinearMap.sub_apply, inner_sub_left] at hr
  have ht := whOperator_energy_le L f
  change inner ℝ ((whFeatureCompression L N f : whFeatureSpan L N) : Lp ℝ 2 (whWindowMeasure L))
      (f : Lp ℝ 2 (whWindowMeasure L)) ≤ ‖(f : Lp ℝ 2 (whWindowMeasure L))‖^2
  rw [whFeatureCompression_coe]
  linarith

noncomputable def whCompressionEigenvalues (L : ℝ) (N : ℕ) :
    Fin (Module.finrank ℝ (whFeatureSpan L N)) → ℝ := by
  letI := whFeatureSpan_finiteDimensional L N
  exact (whFeatureCompression_isSymmetric L N).eigenvalues rfl

noncomputable def whCompressionEigenbasis (L : ℝ) (N : ℕ) :
    OrthonormalBasis (Fin (Module.finrank ℝ (whFeatureSpan L N))) ℝ (whFeatureSpan L N) := by
  letI := whFeatureSpan_finiteDimensional L N
  exact (whFeatureCompression_isSymmetric L N).eigenvectorBasis rfl

theorem whCompressionEigenbasis_apply (L : ℝ) (N : ℕ)
    (i : Fin (Module.finrank ℝ (whFeatureSpan L N))) :
    whFeatureCompression L N (whCompressionEigenbasis L N i) =
      whCompressionEigenvalues L N i • whCompressionEigenbasis L N i := by
  letI := whFeatureSpan_finiteDimensional L N
  exact (whFeatureCompression_isSymmetric L N).apply_eigenvectorBasis rfl i

theorem whCompressionEigenvalues_mem_Icc (L : ℝ) (N : ℕ)
    (i : Fin (Module.finrank ℝ (whFeatureSpan L N))) :
    whCompressionEigenvalues L N i ∈ Set.Icc (0 : ℝ) 1 := by
  have hh := whFeatureCompression_energy_bounds L N (whCompressionEigenbasis L N i)
  rw [whCompressionEigenbasis_apply] at hh
  have he := real_inner_smul_left (whCompressionEigenbasis L N i)
    (whCompressionEigenbasis L N i) (whCompressionEigenvalues L N i)
  rw [he, real_inner_self_eq_norm_sq, (whCompressionEigenbasis L N).norm_eq_one i] at hh
  simpa only [one_pow, mul_one] using hh

theorem whFeatureCompression_toMatrix_eigenbasis (L : ℝ) (N : ℕ) :
    LinearMap.toMatrix (whCompressionEigenbasis L N).toBasis (whCompressionEigenbasis L N).toBasis
      (whFeatureCompression L N) = Matrix.diagonal (whCompressionEigenvalues L N) := by
  letI := whFeatureSpan_finiteDimensional L N
  exact (whFeatureCompression_isSymmetric L N).toMatrix_eigenvectorBasis rfl

theorem whGramSectionDet_eq_prod_eigenvalues (L q : ℝ) (N : ℕ) :
    whGramSectionDet L q N = ∏ i, (1+q*whCompressionEigenvalues L N i) := by
  letI := whFeatureSpan_finiteDimensional L N
  rw [← whFeatureCompression_det,
    ← LinearMap.det_toMatrix (whCompressionEigenbasis L N).toBasis]
  simp only [map_add, map_smul, LinearMap.toMatrix_one, whFeatureCompression_toMatrix_eigenbasis]
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add, Matrix.det_diagonal]
  rfl

theorem sum_whCompressionEigenvalues (L : ℝ) (N : ℕ) :
    (∑ i, whCompressionEigenvalues L N i) = ∑ n ∈ range N, ‖whRankOneTerm L n‖ := by
  letI := whFeatureSpan_finiteDimensional L N
  calc
    _ = LinearMap.trace ℝ (whFeatureSpan L N) (whFeatureCompression L N) := by
      rw [LinearMap.trace_eq_matrix_trace ℝ (whCompressionEigenbasis L N).toBasis,
        whFeatureCompression_toMatrix_eigenbasis, Matrix.trace_diagonal]
    _ = LinearMap.trace ℝ (Fin N → ℝ)
        ((whFeatureAnalysis L N).comp (whFeatureSynthesis L N)) := by
      exact LinearMap.trace_comp_comm' (whFeatureAnalysis L N) (whFeatureSynthesis L N)
    _ = (whGramMatrix L N).trace := by
      rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin N))]
      change (LinearMap.toMatrix' ((whFeatureAnalysis L N).comp (whFeatureSynthesis L N))).trace = _
      rw [whFeatureAnalysisSynthesis_matrix]
    _ = _ := whGramMatrix_trace L N

end KacLimitSet2611
