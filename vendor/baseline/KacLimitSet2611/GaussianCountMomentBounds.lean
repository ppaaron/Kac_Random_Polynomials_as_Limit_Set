import KacLimitSet2611.GaussianZeroBinomial
import KacLimitSet2611.GaussianZeroIntervals

/-! Integrable bounds for count products and falling factorials. -/

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace KacLimitSet2611

theorem gaussianIntervalZeroCount_eq_halfOpen_of_ne_zero {a b : ℝ} {ω : ℕ → ℝ}
    (hb : gaussianRegularProcess b ω ≠ 0) :
    gaussianIntervalZeroCount a b ω =
      {u | u ∈ Ico a b ∧ gaussianRegularProcess u ω = 0}.ncard := by
  apply congrArg Set.ncard
  ext u
  constructor
  · intro h
    have hub : u < b := lt_of_le_of_ne h.1.2 (fun he => hb (he ▸ h.2))
    exact ⟨⟨h.1.1, hub⟩, h.2⟩
  · exact fun h => ⟨⟨h.1.1, h.1.2.le⟩, h.2⟩

theorem gaussianHalfOpenZeroSet_finite (a b : ℝ) (ω : ℕ → ℝ) :
    {u | u ∈ Ico a b ∧ gaussianRegularProcess u ω = 0}.Finite :=
  (gaussianIntervalZeroCount_finite a b ω).subset
    (fun _ hu => ⟨Ico_subset_Icc_self hu.1, hu.2⟩)

theorem integrable_gaussianZeroCount_nat_pow (L : ℝ) (k : ℕ) :
    Integrable (fun ω => (gaussianZeroCount L ω)^k) gaussianCoefficientMeasure := by
  have hm : Measurable (fun ω => (gaussianZeroCount L ω)^k) :=
    (measurable_gaussianZeroCount L).pow_const k
  have hi := (integrable_exp_gaussianZeroCount L 1).const_mul (k.factorial : ℝ)
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards with ω
  have hn := gaussianZeroCount_nonneg L ω
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hn _), one_mul]
  exact ((div_le_iff₀ (by exact_mod_cast Nat.factorial_pos k)).mp
    (Real.pow_div_factorial_le_exp (gaussianZeroCount L ω) hn k)).trans_eq (mul_comm _ _)

theorem lintegral_gaussianNatCount_pow_lt_top (L : ℝ) (k : ℕ) :
    (∫⁻ ω, (gaussianIntervalZeroCount 0 L ω : ℝ≥0∞)^k ∂gaussianCoefficientMeasure) < ∞ := by
  have h := (hasFiniteIntegral_iff_ofReal
    (μ := gaussianCoefficientMeasure) (f := fun ω => (gaussianZeroCount L ω)^k)
    (Filter.Eventually.of_forall (fun ω => pow_nonneg (gaussianZeroCount_nonneg L ω) _))).mp
    (integrable_gaussianZeroCount_nat_pow L k).hasFiniteIntegral
  simpa only [gaussianZeroCount, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast] using h

theorem integrable_gaussianIntervalZeroCount_product {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (L : ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, b i ≤ L) :
    Integrable (fun ω => ∏ i, (gaussianIntervalZeroCount (a i) (b i) ω : ℝ))
      gaussianCoefficientMeasure := by
  have hm : Measurable (fun ω => ∏ i, (gaussianIntervalZeroCount (a i) (b i) ω : ℝ)) :=
    Finset.measurable_prod _ (fun i _ => Measurable.comp (g := fun n : ℕ => (n : ℝ))
      Measurable.of_discrete (measurable_gaussianIntervalZeroCount (a i) (b i)))
  apply (integrable_gaussianZeroCount_nat_pow L (Fintype.card ι)).mono' hm.aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg (fun _ _ => by positivity))]
  have h (i : ι) : (gaussianIntervalZeroCount (a i) (b i) ω : ℝ) ≤ gaussianZeroCount L ω := by
    change (gaussianIntervalZeroCount (a i) (b i) ω : ℝ) ≤ (gaussianIntervalZeroCount 0 L ω : ℝ)
    exact_mod_cast gaussianIntervalZeroCount_mono (ha i) (hb i) ω
  simpa only [Finset.prod_const, Finset.card_univ] using
    Finset.prod_le_prod (s := (Finset.univ : Finset ι))
      (fun i _ => Nat.cast_nonneg (α := ℝ) (gaussianIntervalZeroCount (a i) (b i) ω)) (fun i _ => h i)

theorem integrable_gaussianZeroCount_descFactorial (L : ℝ) (k : ℕ) :
    Integrable (fun ω => ((gaussianIntervalZeroCount 0 L ω).descFactorial k : ℝ))
      gaussianCoefficientMeasure := by
  simpa only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] using
    (integrable_gaussianZeroCount_binomial L k).const_mul (k.factorial : ℝ)

theorem lintegral_gaussianZeroCount_descFactorial_lt_top (L : ℝ) (k : ℕ) :
    (∫⁻ ω, ((gaussianIntervalZeroCount 0 L ω).descFactorial k : ℝ≥0∞)
      ∂gaussianCoefficientMeasure) < ∞ := by
  have h := (hasFiniteIntegral_iff_ofReal
    (μ := gaussianCoefficientMeasure)
    (f := fun ω => ((gaussianIntervalZeroCount 0 L ω).descFactorial k : ℝ))
    (Filter.Eventually.of_forall (fun _ => Nat.cast_nonneg _))).mp
    (integrable_gaussianZeroCount_descFactorial L k).hasFiniteIntegral
  simpa only [ENNReal.ofReal_natCast] using h

end KacLimitSet2611
