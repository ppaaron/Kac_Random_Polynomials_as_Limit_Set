import KacSecondMomentLimitSet.SecondMomentQualitativeCoupling
import KacSecondMomentLimitSet.PrefixBlockAmplitude
import KacSecondMomentLimitSet.IndependentBlockBudgets

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 3000000 in
theorem second_moment_independent_block_budgets
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (β : Bool → ℝ) (hβ : ∀ σ, |β σ| = 1) {u C₀ η D : ℝ}
    (hu : 0 < u) (hC₀ : 0 ≤ C₀) (hη : 0 < η) (hD : 0 < D) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ Q : Measure ((ℕ → ℝ) × (ℕ → ℝ)), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = iidCoefficientMeasure ν ∧ Q.map Prod.snd = gaussianCoefficientMeasure ∧
      ∀ {ι : Type*} [Countable ι] (m : ι → ℕ), (∀ i, N ≤ m i) →
      ∀ (S : Finset ι) (T : ℝ), 0 ≤ T → (S.card : ℝ) ≤ C₀ * T →
      let R := Measure.infinitePi (fun _ : ι => Q)
      R.real {z | η * T ≤ ∑ i ∈ S,
        {z | u ≤ prefixBlockAmplitude β (m i) (z i)}.indicator (fun _ => (1 : ℝ)) z} ≤ Real.exp (-(D * T)) ∧
      R.real {z | (D + 33 * C₀) * T ≤ ∑ i ∈ S, logPrefixBlockAmplitude β (m i) (z i)} ≤ Real.exp (-(D * T)) := by
  classical
  obtain ⟨q, hq, hRare⟩ := independent_rare_block_count_bound hC₀ hη hD
  obtain ⟨Q, hQ, hFirst, hSecondLaw, hGood⟩ :=
    second_moment_qualitative_signed_path_coupling hM hMean hSecond β hβ hu hq
  letI : IsProbabilityMeasure Q := hQ
  obtain ⟨N, hN⟩ := eventually_atTop.mp hGood
  refine ⟨max 1 N, le_max_left _ _, Q, hQ, hFirst, hSecondLaw, ?_⟩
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

end KacSecondMomentLimitSet
