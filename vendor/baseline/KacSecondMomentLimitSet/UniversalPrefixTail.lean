import KacSecondMomentLimitSet.SignedIidFunctionPrefixTail
import KacSecondMomentLimitSet.SignedPrefixEvents
import KacSecondMomentLimitSet.SecondMomentBasics

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology BigOperators

namespace KacSecondMomentLimitSet

theorem universal_signed_prefix_failure_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    {Q : Measure ((ℕ → ℝ) × (ℕ → ℝ))} [IsProbabilityMeasure Q]
    (hFirst : Q.map Prod.fst = iidCoefficientMeasure ν)
    (hSecondLaw : Q.map Prod.snd = gaussianCoefficientMeasure)
    (β : Bool → ℝ) (hβ : ∀ σ, |β σ| = 1) {u : ℝ} (hu : 0 < u) {n : ℕ} (hn : 0 < n) :
    Q.real (signedPrefixFailure β u n) ≤ 16 / u ^ 2 := by
  let E : Set (ℕ → ℝ) := {ξ | ∃ j ≤ n, ∃ σ : Bool,
    (u / 2) * Real.sqrt (n : ℝ) ≤ |∑ i ∈ range j, (β σ) ^ i * ξ i|}
  have hRaw : (iidCoefficientMeasure ν).real E ≤ 2 / (u / 2) ^ 2 := by
    simpa only [id_eq, hSecond, mul_one] using signed_iid_function_prefix_tail
      (fun x : ℝ => x) measurable_id (finite_second_moment_memLp hM) hMean β hβ (half_pos hu) hn
  have hGMean : (∫ x : ℝ, x ∂gaussianReal 0 1) = 0 := by rw [integral_id_gaussianReal]
  have hGSq : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
    have hpull : (∫ ξ, (gaussianCoefficient 0 ξ) ^ 2 ∂gaussianCoefficientMeasure) =
        ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 :=
      (gaussianCoefficient_hasLaw 0).integral_comp (measurable_id.pow_const (2 : ℕ)).aestronglyMeasurable
    exact hpull.symm.trans (gaussianCoefficient_second_moment 0)
  have hGaussian : gaussianCoefficientMeasure.real E ≤ 2 / (u / 2) ^ 2 := by
    simpa only [id_eq, hGSq, mul_one, iidCoefficientMeasure_gaussian] using signed_iid_function_prefix_tail
      (ν := gaussianReal 0 1) (fun x : ℝ => x) measurable_id (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
      hGMean β hβ (half_pos hu) hn
  have hFst : MeasurePreserving Prod.fst Q (iidCoefficientMeasure ν) := ⟨measurable_fst, hFirst⟩
  have hSnd : MeasurePreserving Prod.snd Q gaussianCoefficientMeasure := ⟨measurable_snd, hSecondLaw⟩
  have hSub : signedPrefixFailure β u n ⊆ (Prod.fst ⁻¹' E) ∪ (Prod.snd ⁻¹' E) := by
    intro z hz
    have h := signed_prefix_failure_triangle β u n z.1 (fun _ => 0) z.2 hz
    rcases h with h | h
    · apply Or.inl
      simpa only [signedPrefixFailure, Set.mem_setOf_eq, kacSignedPrefixDifference, sub_zero] using h
    · apply Or.inr
      simpa only [signedPrefixFailure, Set.mem_setOf_eq, kacSignedPrefixDifference, zero_sub, mul_neg,
        sum_neg_distrib, abs_neg] using h
  calc
    _ ≤ Q.real ((Prod.fst ⁻¹' E) ∪ (Prod.snd ⁻¹' E)) := measureReal_mono hSub
    _ ≤ Q.real (Prod.fst ⁻¹' E) + Q.real (Prod.snd ⁻¹' E) := measureReal_union_le _ _
    _ ≤ (iidCoefficientMeasure ν).real E + gaussianCoefficientMeasure.real E :=
      add_le_add (measureReal_preimage_le_of_preserving hFst E) (measureReal_preimage_le_of_preserving hSnd E)
    _ ≤ 2 / (u / 2) ^ 2 + 2 / (u / 2) ^ 2 := add_le_add hRaw hGaussian
    _ = _ := by field_simp <;> ring

end KacSecondMomentLimitSet
