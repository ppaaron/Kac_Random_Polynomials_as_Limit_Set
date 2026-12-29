import KacLimitSet2611.FiniteFeatureKernel
import KacLimitSet2611.WienerHopfKernelPowers
import KacLimitSet2611.WienerHopfPowerTrace

/-! All positive-order finite-compression power traces equal actual closed-chain
kernel integrals, and converge to the full-kernel closed-chain integral. -/

open MeasureTheory Finset Matrix Filter Set
open scoped Topology

namespace KacLimitSet2611

theorem whSectionDensity_eq_featureKernel (N : ℕ) :
    whSectionDensity N = featureKernel (fun i : Fin N => sechFeature i)
      (fun i : Fin N => fun t => (1/Real.pi)*sechFeature i t) := by
  funext x y
  simp only [whSectionDensity, sechSection, featureKernel, mul_sum]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  ring

theorem whFeaturePairMatrix_eq_gram (L : ℝ) (N : ℕ) :
    featurePairMatrix (whWindowMeasure L) (fun i : Fin N => sechFeature i)
      (fun i : Fin N => fun t => (1/Real.pi)*sechFeature i t) = whGramMatrix L N := by
  ext i j
  change (∫ t, ((1/Real.pi)*sechFeature i t)*sechFeature j t ∂whWindowMeasure L) = _
  rw [whGramMatrix_apply]
  convert integral_scaled_sechFeature_pair L i j using 1
  apply integral_congr_ae
  exact ae_of_all _ (fun t => by ring)

theorem whSectionPowerMoment_eq_gram_trace (L : ℝ) (N n : ℕ) :
    whSectionPowerMoment L N n = ((whGramMatrix L N)^(n+1)).trace := by
  unfold whSectionPowerMoment whSectionPowerKernel
  rw [whSectionDensity_eq_featureKernel]
  have h (i j : Fin N) : Integrable
      (fun t => ((1/Real.pi)*sechFeature i t)*sechFeature j t) (whWindowMeasure L) := by
    convert integrable_scaled_sechFeature_pair L i j using 1
    funext t
    ring
  rw [integral_kernelIterate_feature_diagonal _ _ _ h, whFeaturePairMatrix_eq_gram]

theorem whSectionPowerMoment_eq_compression_trace (L : ℝ) (N n : ℕ) :
    whSectionPowerMoment L N n =
      LinearMap.trace ℝ (whFeatureSpan L N) ((whFeatureCompression L N)^(n+1)) := by
  rw [whSectionPowerMoment_eq_gram_trace, whFeatureCompression_trace_pow_succ_eq_gram]

theorem whSectionPowerMoment_eq_spectral_sum (L : ℝ) (N n : ℕ) :
    whSectionPowerMoment L N n = ∑ i, (whCompressionEigenvalues L N i)^(n+1) := by
  rw [whSectionPowerMoment_eq_gram_trace, whGramMatrix_pow_trace_eq_sum_eigenvalues]

theorem tendsto_whCompression_power_trace (L : ℝ) (n : ℕ) :
    Tendsto (fun N => LinearMap.trace ℝ (whFeatureSpan L N)
      ((whFeatureCompression L N)^(n+1))) atTop (𝓝 (whWindowPowerMoment L n)) := by
  simpa only [whSectionPowerMoment_eq_compression_trace] using tendsto_whSectionPowerMoment L n

theorem tendsto_whCompression_spectral_moment (L : ℝ) (n : ℕ) :
    Tendsto (fun N => ∑ i, (whCompressionEigenvalues L N i)^(n+1)) atTop
      (𝓝 (whWindowPowerMoment L n)) := by
  simpa only [whSectionPowerMoment_eq_spectral_sum] using tendsto_whSectionPowerMoment L n

theorem whWindowPowerMoment_bounds (L : ℝ) (hL : 0 ≤ L) (n : ℕ) :
    0 ≤ whWindowPowerMoment L n ∧ whWindowPowerMoment L n ≤ L/Real.pi := by
  have ht := tendsto_whCompression_spectral_moment L n
  exact ⟨ge_of_tendsto' ht (fun N => (whCompression_power_trace_bounds L hL N n).1),
    le_of_tendsto' ht (fun N => (whCompression_power_trace_bounds L hL N n).2)⟩

end KacLimitSet2611
