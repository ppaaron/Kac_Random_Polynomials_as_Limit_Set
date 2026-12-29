import KacChapterSeven.StageCoreMass
import KacChapterSeven.UniformCoupling
import KacSecondMomentLimitSet.SecondMomentRareBlockBudgets

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

/- Adapted from SecondMomentIndependentBlocks.lean. The stage law is quantified after the constants. -/
open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology BigOperators
open KacSecondMomentLimitSet KacFiniteMomentLimitSet

set_option maxHeartbeats 6000000 in
theorem stage_independent_block_budgets
    {V : ℝ}
    (β : Bool → ℝ) (hβ : ∀ σ, |β σ| = 1) {u C₀ η D : ℝ}
    (_hu : 0 < u) (hC₀ : 0 ≤ C₀) (hη : 0 < η) (hD : 0 < D) :
    ∃ p > 0, ∀ N₀ : ℕ, ∃ N : ℕ, 1 ≤ N ∧
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], StageAtMost V ν →
      ∀ Q, CoupledToGaussian ν Q → (∀ n ≥ N₀, Q.real (signedPrefixFailure β u n) ≤ p) →
      ∀ {ι : Type*} [Countable ι] (m : ι → ℕ), (∀ i, N ≤ m i) →
      ∀ (S : Finset ι) (T : ℝ), 0 ≤ T → (S.card : ℝ) ≤ C₀ * T →
      let R := Measure.infinitePi (fun _ : ι => Q)
      R.real {z | η * T ≤ ∑ i ∈ S,
        {z | u ≤ prefixBlockAmplitude β (m i) (z i)}.indicator (fun _ => (1 : ℝ)) z} ≤ Real.exp (-(D * T)) ∧
      R.real {z | (D + 33 * C₀) * T ≤ ∑ i ∈ S, logPrefixBlockAmplitude β (m i) (z i)} ≤ Real.exp (-(D * T)) := by
  classical
  obtain ⟨q, hq, hRare⟩ := independent_rare_block_count_bound hC₀ hη hD
  refine ⟨q, hq, fun N => ⟨max 1 N, le_max_left _ _, ?_⟩⟩
  intro ν _ hν Q hCouple hN
  obtain ⟨hM,hMean,hSecond⟩ := stage_moments hν
  obtain ⟨hQ,hFirst,hSecondLaw⟩ := hCouple
  letI : IsProbabilityMeasure Q := hQ
  intro ι _ m hm S T hT hCard
  let R := Measure.infinitePi (fun _ : ι => Q)
  have hEval (i : ι) : MeasurePreserving (fun z : ι → ((ℕ → ℝ) × (ℕ → ℝ)) => z i) R Q :=
    measurePreserving_eval_infinitePi (fun _ : ι => Q) i
  have hPos (i : ι) : 0 < m i := by
    have hh := (le_max_left 1 N).trans (hm i)
    omega
  have hCoords : iIndepFun (fun i (z : ι → ((ℕ → ℝ) × (ℕ → ℝ))) => z i) R :=
    iIndepFun_infinitePi (P := fun _ : ι => Q) (X := fun _ => id) (fun _ => measurable_id)
  let e (i : ι) : Set ((ℕ → ℝ) × (ℕ → ℝ)) := {z | u ≤ prefixBlockAmplitude β (m i) z}
  let E (i : ι) : Set (ι → ((ℕ → ℝ) × (ℕ → ℝ))) := (fun z => z i) ⁻¹' e i
  have he (i : ι) : MeasurableSet (e i) := measurableSet_le measurable_const (measurable_prefixBlockAmplitude β (m i))
  have hE (i : ι) : MeasurableSet (E i) := (he i).preimage (measurable_pi_apply i)
  have hFlags : iIndepFun (fun i => (E i).indicator (fun _ => (1 : ℝ))) R := by
    have hh := hCoords.comp (fun i => (e i).indicator (fun _ => (1 : ℝ)))
      (fun i => measurable_const.indicator (he i))
    convert hh using 1
  have hSmall (i : ι) : R.real (E i) ≤ q := by
    have hEq : e i = signedPrefixFailure β u (m i) := by
      ext z
      exact prefixBlockAmplitude_ge_iff β u (m i) (hPos i) z
    refine (measureReal_preimage_le_of_preserving (hEval i) (e i)).trans ?_
    rw [hEq]
    exact hN (m i) ((le_max_right 1 N).trans (hm i))
  have hBad := hRare E hE hFlags S T hT hCard (fun i _ => hSmall i)
  let W (i : ι) (z : ι → ((ℕ → ℝ) × (ℕ → ℝ))) := logPrefixBlockAmplitude β (m i) (z i)
  have hW (i : ι) : Measurable (W i) := (measurable_logPrefixBlockAmplitude β (m i)).comp (measurable_pi_apply i)
  have hWInd : iIndepFun W R := hCoords.comp (fun i => logPrefixBlockAmplitude β (m i))
    (fun i => measurable_logPrefixBlockAmplitude β (m i))
  have hOne (i : ι) := universal_logPrefixBlockAmplitude_mgf hM hMean hSecond hFirst hSecondLaw β hβ (m i) (hPos i)
  have hExp (i : ι) : Integrable (fun z => Real.exp (W i z)) R :=
    (hEval i).integrable_comp_of_integrable (hOne i).1
  have hMGF (i : ι) : mgf (W i) R 1 ≤ 34 := by
    have hLaw : HasLaw (fun z : ι → ((ℕ → ℝ) × (ℕ → ℝ)) => z i) Q R :=
      ⟨(measurable_pi_apply i).aemeasurable, (hEval i).map_eq⟩
    have heq : (∫ z, Real.exp (W i z) ∂ R) = ∫ w, Real.exp (logPrefixBlockAmplitude β (m i) w) ∂Q :=
      hLaw.integral_comp (measurable_logPrefixBlockAmplitude β (m i)).exp.aestronglyMeasurable
    change (∫ z, Real.exp (1 * W i z) ∂ R) ≤ 34
    simp only [one_mul]
    have hBound : (∫ w, Real.exp (logPrefixBlockAmplitude β (m i) w) ∂Q) ≤ 34 := by
      simpa only [mgf, one_mul] using (hOne i).2
    exact heq.trans_le hBound
  obtain ⟨B, hB, hBEq, hLog⟩ := independent_logarithmic_amplitude_budget W hW hWInd
    (by norm_num : (1 : ℝ) ≤ 34) hC₀ hD hExp hMGF
  have hLog' := hLog S T hT hCard
  rw [hBEq] at hLog'
  norm_num only [show (34 : ℝ) - 1 = 33 by norm_num] at hLog'
  exact ⟨hBad, hLog'⟩

/- Adapted from SecondMomentRareBlockBudgets.lean. The stage law is quantified after the constants. -/
open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology BigOperators
open KacSecondMomentLimitSet KacFiniteMomentLimitSet

set_option maxHeartbeats 6000000 in
theorem stage_rare_block_budgets
    {V : ℝ}
    (β : Bool → ℝ) (hβ : ∀ σ, |β σ| = 1) {u C₀ δ η : ℝ}
    (_hu : 0 < u) (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ p > 0, ∀ N₀ : ℕ, ∃ N : ℕ, 1 ≤ N ∧
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], StageAtMost V ν →
      ∀ Q, CoupledToGaussian ν Q → (∀ n ≥ N₀, Q.real (signedPrefixFailure β u n) ≤ p) →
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
  refine ⟨min q₀ q₁, lt_min hq₀ hq₁, fun N => ⟨max 1 N, le_max_left _ _, ?_⟩⟩
  intro ν _ hν Q hCouple hN
  obtain ⟨hM,hMean,hSecond⟩ := stage_moments hν
  obtain ⟨hQ,hFirst,hGaussian⟩ := hCouple
  letI : IsProbabilityMeasure Q := hQ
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

end KacChapterSeven
