import KacSecondMomentLimitSet.UniversalPrefixTail
import KacSecondMomentLimitSet.WeakQuadraticTailIntegral

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology BigOperators

namespace KacSecondMomentLimitSet

noncomputable def prefixBlockAmplitude (β : Bool → ℝ) (n : ℕ)
    (z : (ℕ → ℝ) × (ℕ → ℝ)) : ℝ :=
  ((univ : Finset (Bool × Fin (n + 1))).sup' univ_nonempty
    (fun r => |kacSignedPrefixDifference z.1 z.2 (β r.1) r.2.val|)) / Real.sqrt (n : ℝ)

theorem measurable_prefixBlockAmplitude (β : Bool → ℝ) (n : ℕ) : Measurable (prefixBlockAmplitude β n) := by
  let f (r : Bool × Fin (n + 1)) (z : (ℕ → ℝ) × (ℕ → ℝ)) :=
    |kacSignedPrefixDifference z.1 z.2 (β r.1) r.2.val|
  have hEach (r : Bool × Fin (n + 1)) : Measurable (f r) :=
    (Finset.measurable_sum _ (fun i _ =>
      (((measurable_pi_apply i).comp measurable_fst).sub ((measurable_pi_apply i).comp measurable_snd)).const_mul _)).abs
  have hm := (Finset.measurable_sup' (s := (univ : Finset (Bool × Fin (n + 1))))
    univ_nonempty (fun r _ => hEach r)).div_const (Real.sqrt (n : ℝ))
  simpa only [Finset.sup'_apply, f, prefixBlockAmplitude] using hm

theorem prefixBlockAmplitude_nonneg (β : Bool → ℝ) (n : ℕ) (z : (ℕ → ℝ) × (ℕ → ℝ)) :
    0 ≤ prefixBlockAmplitude β n z := by
  apply div_nonneg _ (Real.sqrt_nonneg _)
  have hh := Finset.le_sup' (fun r : Bool × Fin (n + 1) =>
    |kacSignedPrefixDifference z.1 z.2 (β r.1) r.2.val|)
    (mem_univ (false, (⟨0, by omega⟩ : Fin (n + 1))))
  exact (abs_nonneg _).trans hh

theorem prefixBlockAmplitude_ge_iff (β : Bool → ℝ) (u : ℝ) (n : ℕ) (hn : 0 < n)
    (z : (ℕ → ℝ) × (ℕ → ℝ)) :
    u ≤ prefixBlockAmplitude β n z ↔ z ∈ signedPrefixFailure β u n := by
  rw [prefixBlockAmplitude, le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)), Finset.le_sup'_iff]
  constructor
  · rintro ⟨⟨σ, j⟩, _, hj⟩
    exact ⟨j.val, by have hh := j.isLt; omega, σ, hj⟩
  · rintro ⟨j, hj, σ, hσ⟩
    exact ⟨(σ, (⟨j, by omega⟩ : Fin (n + 1))), mem_univ _, hσ⟩

theorem prefixBlockAmplitude_integrable
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    {Q : Measure ((ℕ → ℝ) × (ℕ → ℝ))} [IsProbabilityMeasure Q]
    (hFirst : Q.map Prod.fst = iidCoefficientMeasure ν)
    (hSecondLaw : Q.map Prod.snd = gaussianCoefficientMeasure) (β : Bool → ℝ) (n : ℕ) :
    Integrable (prefixBlockAmplitude β n) Q := by
  have hFst : MeasurePreserving Prod.fst Q (iidCoefficientMeasure ν) := ⟨measurable_fst, hFirst⟩
  have hSnd : MeasurePreserving Prod.snd Q gaussianCoefficientMeasure := ⟨measurable_snd, hSecondLaw⟩
  have hRaw (i : ℕ) : MemLp (fun z : (ℕ → ℝ) × (ℕ → ℝ) => z.1 i) 2 Q := by
    have hi : MeasurePreserving (fun ξ : ℕ → ℝ => ξ i) (iidCoefficientMeasure ν) ν :=
      ⟨measurable_pi_apply i, (iidCoefficient_hasLaw ν i).map_eq⟩
    exact (finite_second_moment_memLp hM).comp_measurePreserving (hi.comp hFst)
  have hGaussian (i : ℕ) : MemLp (fun z : (ℕ → ℝ) × (ℕ → ℝ) => z.2 i) 2 Q :=
    (gaussianCoefficient_memLp i).comp_measurePreserving hSnd
  let f (r : Bool × Fin (n + 1)) (z : (ℕ → ℝ) × (ℕ → ℝ)) :=
    |kacSignedPrefixDifference z.1 z.2 (β r.1) r.2.val|
  have hEach (r : Bool × Fin (n + 1)) : Integrable (f r) Q := by
    have hl := memLp_finite_sum_two (fun i => ((hRaw i).sub (hGaussian i)).const_mul ((β r.1) ^ i)) (range r.2.val)
    simpa only [Real.norm_eq_abs, f, kacSignedPrefixDifference] using hl.norm.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hSupI : Integrable ((univ : Finset (Bool × Fin (n + 1))).sup' univ_nonempty f) Q :=
    Finset.sup'_induction (H := univ_nonempty) (f := f)
      (p := fun g : ((ℕ → ℝ) × (ℕ → ℝ)) → ℝ => Integrable g Q)
      (fun _ hf _ hg => hf.sup hg) (fun r _ => hEach r)
  simpa only [Finset.sup'_apply, f, prefixBlockAmplitude] using hSupI.div_const (Real.sqrt (n : ℝ))

theorem universal_prefixBlockAmplitude_first_moment
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    {Q : Measure ((ℕ → ℝ) × (ℕ → ℝ))} [IsProbabilityMeasure Q]
    (hFirst : Q.map Prod.fst = iidCoefficientMeasure ν)
    (hSecondLaw : Q.map Prod.snd = gaussianCoefficientMeasure)
    (β : Bool → ℝ) (hβ : ∀ σ, |β σ| = 1) (n : ℕ) (hn : 0 < n) :
    (∫ z, prefixBlockAmplitude β n z ∂Q) ≤ 33 := by
  apply (integral_le_of_weak_quadratic_tail (measurable_prefixBlockAmplitude β n)
    (prefixBlockAmplitude_integrable hM hFirst hSecondLaw β n)
    (prefixBlockAmplitude_nonneg β n) (by norm_num : (0 : ℝ) ≤ 16) ?_).trans_eq (by norm_num)
  intro t ht
  have hSub : {z | t < prefixBlockAmplitude β n z} ⊆ signedPrefixFailure β t n :=
    fun z hz => (prefixBlockAmplitude_ge_iff β t n hn z).mp hz.le
  exact (measureReal_mono hSub).trans (universal_signed_prefix_failure_tail hM hMean hSecond hFirst hSecondLaw β hβ ht hn)

noncomputable def logPrefixBlockAmplitude (β : Bool → ℝ) (n : ℕ)
    (z : (ℕ → ℝ) × (ℕ → ℝ)) : ℝ := Real.log (max 1 (prefixBlockAmplitude β n z))

theorem measurable_logPrefixBlockAmplitude (β : Bool → ℝ) (n : ℕ) :
    Measurable (logPrefixBlockAmplitude β n) :=
  (measurable_const.sup (measurable_prefixBlockAmplitude β n)).log

theorem logPrefixBlockAmplitude_nonneg (β : Bool → ℝ) (n : ℕ) (z : (ℕ → ℝ) × (ℕ → ℝ)) :
    0 ≤ logPrefixBlockAmplitude β n z := Real.log_nonneg (le_max_left _ _)

theorem universal_logPrefixBlockAmplitude_mgf
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    {Q : Measure ((ℕ → ℝ) × (ℕ → ℝ))} [IsProbabilityMeasure Q]
    (hFirst : Q.map Prod.fst = iidCoefficientMeasure ν)
    (hSecondLaw : Q.map Prod.snd = gaussianCoefficientMeasure)
    (β : Bool → ℝ) (hβ : ∀ σ, |β σ| = 1) (n : ℕ) (hn : 0 < n) :
    Integrable (fun z => Real.exp (logPrefixBlockAmplitude β n z)) Q ∧
      mgf (logPrefixBlockAmplitude β n) Q 1 ≤ 34 := by
  have hAmpI := prefixBlockAmplitude_integrable hM hFirst hSecondLaw β n
  have heq (z : (ℕ → ℝ) × (ℕ → ℝ)) : Real.exp (logPrefixBlockAmplitude β n z) = max 1 (prefixBlockAmplitude β n z) :=
    Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))
  constructor
  · simpa only [heq] using (integrable_const (1 : ℝ)).sup hAmpI
  · change (∫ z, Real.exp (1 * logPrefixBlockAmplitude β n z) ∂Q) ≤ 34
    simp only [one_mul, heq]
    have hBound := integral_mono ((integrable_const (1 : ℝ)).sup hAmpI)
      ((integrable_const 1).add hAmpI) (fun z => by
        change max 1 (prefixBlockAmplitude β n z) ≤ 1 + prefixBlockAmplitude β n z
        have hnz := prefixBlockAmplitude_nonneg β n z
        exact max_le (by linarith only [hnz]) (by linarith))
    change (∫ z, max 1 (prefixBlockAmplitude β n z) ∂Q) ≤ (∫ z, 1 + prefixBlockAmplitude β n z ∂Q) at hBound
    have hAdd := integral_add (integrable_const (1 : ℝ)) hAmpI
    simp only [Pi.add_apply, integral_const, probReal_univ, smul_eq_mul, one_mul] at hAdd
    have hFirstMoment := universal_prefixBlockAmplitude_first_moment hM hMean hSecond hFirst hSecondLaw β hβ n hn
    rw [hAdd] at hBound
    linarith only [hBound, hFirstMoment]

end KacSecondMomentLimitSet
