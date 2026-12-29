import KacSecondMomentLimitSet.IndependentRareLogBudget
import KacSecondMomentLimitSet.SecondMomentIndependentBlocks

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 4000000 in
theorem second_moment_rare_block_budgets
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (β : Bool → ℝ) (hβ : ∀ σ, |β σ| = 1) {u C₀ δ η : ℝ}
    (hu : 0 < u) (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ Q : Measure ((ℕ → ℝ) × (ℕ → ℝ)), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = iidCoefficientMeasure ν ∧ Q.map Prod.snd = gaussianCoefficientMeasure ∧
      ∀ {ι : Type*} [Countable ι] (m : ι → ℕ), (∀ i, N ≤ m i) →
      ∀ (S : Finset ι) (T : ℝ), 0 ≤ T → (S.card : ℝ) ≤ C₀ * T →
      let R := Measure.infinitePi (fun _ : ι => Q)
      R.real {sample | δ * T ≤ ∑ i ∈ S,
        {sample | u ≤ prefixBlockAmplitude β (m i) (sample i)}.indicator (fun _ => (1 : ℝ)) sample} ≤ Real.exp (-T) ∧
      R.real {sample | η * T ≤ ∑ i ∈ S,
        {sample | u ≤ prefixBlockAmplitude β (m i) (sample i)}.indicator
          (fun sample => logPrefixBlockAmplitude β (m i) (sample i)) sample} ≤ Real.exp (-(η / 4 * T)) := by
  classical
  obtain ⟨q₀, hq₀, hRare⟩ := independent_rare_block_count_bound hC₀ hδ (by norm_num : (0 : ℝ) < 1)
  obtain ⟨q₁, hq₁, hLogRare⟩ := independent_rare_logarithmic_budget (by norm_num : (0 : ℝ) ≤ 34) hC₀ hη
  obtain ⟨Q, hQ, hFirst, hGaussian, hGood⟩ :=
    second_moment_qualitative_signed_path_coupling hM hMean hSecond β hβ hu (lt_min hq₀ hq₁)
  letI : IsProbabilityMeasure Q := hQ
  obtain ⟨N, hN⟩ := eventually_atTop.mp hGood
  refine ⟨max 1 N, le_max_left _ _, Q, hQ, hFirst, hGaussian, ?_⟩
  intro ι _ m hm S T hT hCard
  let R := Measure.infinitePi (fun _ : ι => Q)
  have hEval (i : ι) : MeasurePreserving (fun sample : ι → ((ℕ → ℝ) × (ℕ → ℝ)) => sample i) R Q :=
    measurePreserving_eval_infinitePi (fun _ : ι => Q) i
  have hPos (i : ι) : 0 < m i := by have hh := (le_max_left 1 N).trans (hm i); omega
  have hCoords : iIndepFun (fun i (sample : ι → ((ℕ → ℝ) × (ℕ → ℝ))) => sample i) R :=
    iIndepFun_infinitePi (P := fun _ : ι => Q) (X := fun _ => id) (fun _ => measurable_id)
  let e (i : ι) : Set ((ℕ → ℝ) × (ℕ → ℝ)) := {z | u ≤ prefixBlockAmplitude β (m i) z}
  let E (i : ι) : Set (ι → ((ℕ → ℝ) × (ℕ → ℝ))) := (fun sample => sample i) ⁻¹' e i
  let W (i : ι) (sample : ι → ((ℕ → ℝ) × (ℕ → ℝ))) := logPrefixBlockAmplitude β (m i) (sample i)
  have he (i : ι) : MeasurableSet (e i) := measurableSet_le measurable_const (measurable_prefixBlockAmplitude β (m i))
  have hE (i : ι) : MeasurableSet (E i) := (he i).preimage (measurable_pi_apply i)
  have hW (i : ι) : Measurable (W i) := (measurable_logPrefixBlockAmplitude β (m i)).comp (measurable_pi_apply i)
  have hSmall (i : ι) : R.real (E i) ≤ min q₀ q₁ := by
    have hEq : e i = signedPrefixFailure β u (m i) := by
      ext z
      exact prefixBlockAmplitude_ge_iff β u (m i) (hPos i) z
    refine (measureReal_preimage_le_of_preserving (hEval i) (e i)).trans ?_
    rw [hEq]
    exact hN (m i) ((le_max_right 1 N).trans (hm i))
  have hFlags : iIndepFun (fun i => (E i).indicator (fun _ => (1 : ℝ))) R := by
    convert hCoords.comp (fun i => (e i).indicator (fun _ => (1 : ℝ)))
      (fun i => measurable_const.indicator (he i)) using 1
  have hWeighted : iIndepFun (fun i => (E i).indicator (W i)) R := by
    convert hCoords.comp (fun i => (e i).indicator (logPrefixBlockAmplitude β (m i)))
      (fun i => (measurable_logPrefixBlockAmplitude β (m i)).indicator (he i)) using 1
  have hMoment (i : ι) := universal_logPrefixBlockAmplitude_mgf hM hMean hSecond hFirst hGaussian β hβ (m i) (hPos i)
  have hExp (i : ι) : Integrable (fun sample => Real.exp (W i sample)) R :=
    (hEval i).integrable_comp_of_integrable (hMoment i).1
  have hIntegral (i : ι) : (∫ sample, Real.exp (W i sample) ∂ R) ≤ 34 := by
    have hLaw : HasLaw (fun sample : ι → ((ℕ → ℝ) × (ℕ → ℝ)) => sample i) Q R :=
      ⟨(measurable_pi_apply i).aemeasurable, (hEval i).map_eq⟩
    have hEq := hLaw.integral_comp (measurable_logPrefixBlockAmplitude β (m i)).exp.aestronglyMeasurable
    have hBound : (∫ z, Real.exp (logPrefixBlockAmplitude β (m i) z) ∂ Q) ≤ 34 := by
      simpa only [mgf, one_mul] using (hMoment i).2
    exact hEq.trans_le hBound
  constructor
  · simpa only [one_mul] using hRare E hE hFlags S T hT hCard
      (fun i _ => (hSmall i).trans (min_le_left _ _))
  · exact hLogRare W hW E hE hWeighted hExp hIntegral
      (fun i => (hSmall i).trans (min_le_right _ _)) S T hT hCard

end KacSecondMomentLimitSet
