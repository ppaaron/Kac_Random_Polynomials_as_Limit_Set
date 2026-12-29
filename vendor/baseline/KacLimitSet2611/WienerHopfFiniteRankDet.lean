import KacLimitSet2611.WienerHopfGram

/-! Exact finite-dimensional determinant identity for the actual rank-N operator.
The compression acts on the span of the actual L2 feature vectors. No linear
independence of those vectors, or equality between their number and the span dimension,
is assumed. The determinant is the basis-independent finite-dimensional one. -/

open MeasureTheory Matrix Finset InnerProductSpace

namespace KacLimitSet2611

theorem linear_det_one_add_smul_comp_comm {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (S : E →ₗ[ℝ] F) (A : F →ₗ[ℝ] E) (q : ℝ) :
    LinearMap.det (1+q • (S.comp A)) = LinearMap.det (1+q • (A.comp S)) := by
  classical
  let bE := Module.finBasis ℝ E
  let bF := Module.finBasis ℝ F
  rw [← LinearMap.det_toMatrix bF, ← LinearMap.det_toMatrix bE]
  simp only [map_add, map_smul, LinearMap.toMatrix_one]
  rw [LinearMap.toMatrix_comp bF bE bF, LinearMap.toMatrix_comp bE bF bE,
    ← Matrix.smul_mul, Matrix.det_one_add_mul_comm, Matrix.mul_smul]

noncomputable def whFeatureSpan (L : ℝ) (N : ℕ) : Submodule ℝ (Lp ℝ 2 (whWindowMeasure L)) :=
  Submodule.span ℝ (Set.range (fun i : Fin N => whFeatureL2 L i))

theorem whFeatureSpan_finiteDimensional (L : ℝ) (N : ℕ) :
    FiniteDimensional ℝ (whFeatureSpan L N) :=
  Module.Finite.span_of_finite ℝ (Set.finite_range _)

noncomputable def whFeatureSpanVector (L : ℝ) (N : ℕ) (i : Fin N) : whFeatureSpan L N :=
  ⟨whFeatureL2 L i, Submodule.subset_span ⟨i, rfl⟩⟩

noncomputable def whFeatureSynthesis (L : ℝ) (N : ℕ) :
    (Fin N → ℝ) →ₗ[ℝ] whFeatureSpan L N :=
  ∑ i : Fin N, (LinearMap.proj i).smulRight (whFeatureSpanVector L N i)

noncomputable def whFeatureAnalysis (L : ℝ) (N : ℕ) :
    whFeatureSpan L N →ₗ[ℝ] (Fin N → ℝ) :=
  LinearMap.pi (fun i => (1/Real.pi) •
    ((innerSL ℝ (whFeatureL2 L i)).toLinearMap.comp (whFeatureSpan L N).subtype))

noncomputable def whFeatureCompression (L : ℝ) (N : ℕ) :
    whFeatureSpan L N →ₗ[ℝ] whFeatureSpan L N :=
  (whFeatureSynthesis L N).comp (whFeatureAnalysis L N)

theorem whFeatureSynthesis_coe (L : ℝ) (N : ℕ) (x : Fin N → ℝ) :
    ((whFeatureSynthesis L N x : whFeatureSpan L N) : Lp ℝ 2 (whWindowMeasure L)) =
      ∑ i : Fin N, x i • whFeatureL2 L i := by
  simp [whFeatureSynthesis, whFeatureSpanVector]

theorem whFeatureAnalysis_apply (L : ℝ) (N : ℕ) (f : whFeatureSpan L N) (i : Fin N) :
    whFeatureAnalysis L N f i = (1/Real.pi)*inner ℝ (whFeatureL2 L i) (f : Lp ℝ 2 (whWindowMeasure L)) := rfl

/-- The finite-dimensional map is the restriction of the already verified actual section. -/
theorem whFeatureCompression_coe (L : ℝ) (N : ℕ) (f : whFeatureSpan L N) :
    ((whFeatureCompression L N f : whFeatureSpan L N) : Lp ℝ 2 (whWindowMeasure L)) =
      whFeatureSection L N f := by
  rw [whFeatureCompression, LinearMap.comp_apply, whFeatureSynthesis_coe]
  simp only [whFeatureAnalysis_apply, whFeatureSection, ContinuousLinearMap.sum_apply,
    whRankOneTerm, ContinuousLinearMap.smul_apply, rankOne_apply, ← SemigroupAction.mul_smul]
  exact Fin.sum_univ_eq_sum_range
    (fun n => ((1/Real.pi)*inner ℝ (whFeatureL2 L n) (f : Lp ℝ 2 (whWindowMeasure L))) • whFeatureL2 L n) N

theorem whFeatureAnalysisSynthesis_matrix (L : ℝ) (N : ℕ) :
    LinearMap.toMatrix' ((whFeatureAnalysis L N).comp (whFeatureSynthesis L N)) =
      whGramMatrix L N := by
  ext i j
  simp [LinearMap.toMatrix'_apply, whFeatureAnalysis_apply, whFeatureSynthesis_coe,
    whGramMatrix_apply]

/-- Every real tilt has the exact finite-rank/Gram determinant identity. -/
theorem whFeatureCompression_det (L q : ℝ) (N : ℕ) :
    LinearMap.det (1+q • whFeatureCompression L N) = whGramSectionDet L q N := by
  letI := whFeatureSpan_finiteDimensional L N
  rw [whFeatureCompression, linear_det_one_add_smul_comp_comm,
    ← LinearMap.det_toMatrix', map_add, map_smul, LinearMap.toMatrix'_one,
    whFeatureAnalysisSynthesis_matrix, whGramSectionDet_eq_det]

theorem tendsto_whFeatureCompression_det (L q : ℝ) (hq : 0 ≤ q) :
    Filter.Tendsto (fun N => LinearMap.det (1+q • whFeatureCompression L N))
      Filter.atTop (nhds (whGramDetLimit L q)) := by
  simpa only [whFeatureCompression_det] using tendsto_whGramSectionDet L q hq

end KacLimitSet2611
