import KacSecondMomentLimitSet.PrefixMaximalTailReduction
import KacSecondMomentLimitSet.SubgaussianHalfTail
import KacSecondMomentLimitSet.GaussianPrefixSubgaussian

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set KacLimitSet2611
open scoped NNReal BigOperators

namespace KacSecondMomentLimitSet

theorem independent_prefix_maximal_subgaussian_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (N : ℕ) {c : ℝ≥0} (hc : 0 < c) {M : ℝ} (hM : 4 ≤ M)
    (hMGF : ∀ j ≤ N, HasSubgaussianMGF (realPrefixSum (fun i => X (j+i)) (N-j)) c P) :
    P.real {ω | ∃ j ≤ N, M*Real.sqrt (c : ℝ) ≤ |realPrefixSum X j ω|} ≤ 4*Real.exp (-M^2/8) := by
  have hTail (j : ℕ) (hj : j ≤ N) : (1/2 : ℝ) ≤
      P.real {ω | |realPrefixSum (fun i => X (j+i)) (N-j) ω| < (M*Real.sqrt (c : ℝ))/2} :=
    subgaussian_half_scale_good_probability (hMGF j hj) (measurable_realPrefixSum (fun i => hX (j+i)) (N-j)) hc hM
  have hReduction := prefix_maximal_abs_tail_reduction hX hInd N (M*Real.sqrt (c : ℝ)) hTail
  have hEndMGF : HasSubgaussianMGF (realPrefixSum X N) c P := by
    simpa only [Nat.zero_add,Nat.sub_zero] using hMGF 0 (Nat.zero_le _)
  have hEnd := subgaussian_half_scale_tail hEndMGF hc (by linarith : 0 ≤ M)
  exact hReduction.trans (by linarith only [hEnd])

theorem gaussian_prefix_maximal_subgaussian_tail (N : ℕ) {M : ℝ} (hM : 4 ≤ M) :
    gaussianCoefficientMeasure.real {g | ∃ j ≤ N, M*Real.sqrt ((N : ℝ)+1) ≤ |realPrefixSum gaussianCoefficient j g|} ≤
      4*Real.exp (-M^2/8) := by
  apply independent_prefix_maximal_subgaussian_tail (P := gaussianCoefficientMeasure) measurable_gaussianCoefficient gaussianCoefficient_independent
    N (c := ⟨(N : ℝ)+1,by positivity⟩) (show (0 : ℝ) < (N : ℝ)+1 by positivity) hM
  intro j hj
  have hPrefix := gaussian_prefix_has_subgaussian_mgf N (N-j) (by omega)
  have hTail := gaussian_tail_path_preserving j
  have hMapped : HasSubgaussianMGF (realPrefixSum gaussianCoefficient (N-j)) (⟨(N : ℝ)+1,by positivity⟩ : ℝ≥0)
      (gaussianCoefficientMeasure.map (fun g : ℕ → ℝ => fun i => g (j+i))) := by rwa [hTail.map_eq]
  exact HasSubgaussianMGF.of_map hTail.measurable.aemeasurable hMapped

end KacSecondMomentLimitSet
