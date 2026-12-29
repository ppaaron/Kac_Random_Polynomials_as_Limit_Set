import KacLimitSet2611.WienerHopfDeterminantPositive

/-! Positive powers of the actual compression have the same traces as the Gram matrix.
The exponent zero is deliberately excluded from the rectangular comparison. -/

open Finset MeasureTheory Matrix

namespace KacLimitSet2611

theorem linear_pow_comp_intertwine {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (f : E →ₗ[ℝ] F) (g : F →ₗ[ℝ] E) (n : ℕ) :
    ((g.comp f)^n).comp g = g.comp ((f.comp g)^n) := by
  induction n with
  | zero => ext x; rfl
  | succ n ih =>
      rw [pow_succ, pow_succ]
      ext x
      change ((g.comp f)^n) (g (f (g x))) = g (((f.comp g)^n) (f (g x)))
      exact congrArg (fun h : F →ₗ[ℝ] E => h (f (g x))) ih

theorem linear_trace_comp_pow_succ {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (f : E →ₗ[ℝ] F) (g : F →ₗ[ℝ] E) (n : ℕ) :
    LinearMap.trace ℝ E ((g.comp f)^(n+1)) =
      LinearMap.trace ℝ F ((f.comp g)^(n+1)) := by
  calc
    _ = LinearMap.trace ℝ E ((((g.comp f)^n).comp g).comp f) := by
      rw [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_assoc]
    _ = LinearMap.trace ℝ F (f.comp (((g.comp f)^n).comp g)) :=
      LinearMap.trace_comp_comm' f _
    _ = _ := by
      rw [linear_pow_comp_intertwine, pow_succ', Module.End.mul_eq_comp, LinearMap.comp_assoc]

theorem whFeatureCompression_trace_pow (L : ℝ) (N n : ℕ) :
    LinearMap.trace ℝ (whFeatureSpan L N) ((whFeatureCompression L N)^n) =
      ∑ i, (whCompressionEigenvalues L N i)^n := by
  letI := whFeatureSpan_finiteDimensional L N
  rw [LinearMap.trace_eq_matrix_trace ℝ (whCompressionEigenbasis L N).toBasis,
    ← LinearMap.toMatrix_pow, whFeatureCompression_toMatrix_eigenbasis,
    Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

theorem whFeatureCompression_trace_pow_succ_eq_gram (L : ℝ) (N n : ℕ) :
    LinearMap.trace ℝ (whFeatureSpan L N) ((whFeatureCompression L N)^(n+1)) =
      ((whGramMatrix L N)^(n+1)).trace := by
  letI := whFeatureSpan_finiteDimensional L N
  rw [whFeatureCompression, linear_trace_comp_pow_succ,
    LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin N)), ← LinearMap.toMatrix_pow]
  change ((LinearMap.toMatrix' ((whFeatureAnalysis L N).comp (whFeatureSynthesis L N)))^(n+1)).trace = _
  rw [whFeatureAnalysisSynthesis_matrix]

theorem whGramMatrix_pow_trace_eq_sum_eigenvalues (L : ℝ) (N n : ℕ) :
    ((whGramMatrix L N)^(n+1)).trace = ∑ i, (whCompressionEigenvalues L N i)^(n+1) := by
  rw [← whFeatureCompression_trace_pow_succ_eq_gram, whFeatureCompression_trace_pow]

theorem whCompression_power_trace_bounds (L : ℝ) (hL : 0 ≤ L) (N n : ℕ) :
    0 ≤ (∑ i, (whCompressionEigenvalues L N i)^(n+1)) ∧
      (∑ i, (whCompressionEigenvalues L N i)^(n+1)) ≤ L/Real.pi := by
  constructor
  · exact sum_nonneg (fun i _ => pow_nonneg (whCompressionEigenvalues_mem_Icc L N i).1 _)
  · apply le_trans (sum_le_sum (fun i _ => ?_)) (sum_whCompressionEigenvalues_le L hL N)
    have hh : (whCompressionEigenvalues L N i)^n ≤ 1 :=
      pow_le_one₀ (whCompressionEigenvalues_mem_Icc L N i).1 (whCompressionEigenvalues_mem_Icc L N i).2
    rw [pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hh
      (whCompressionEigenvalues_mem_Icc L N i).1

end KacLimitSet2611
