import KacLimitSet2611.GaussianZeroCount

/-! The constructed measurable counts count zeros of the original power series
on the same coefficient samples, simultaneously on all transformed intervals. -/

open MeasureTheory Set

namespace KacLimitSet2611

theorem real_tanh_strictMono : StrictMono Real.tanh := by
  intro a b hab
  apply (Real.artanh_lt_artanh_iff
    ⟨Real.neg_one_lt_tanh a,Real.tanh_lt_one a⟩
    ⟨Real.neg_one_lt_tanh b,Real.tanh_lt_one b⟩).mp
  simpa only [Real.artanh_tanh] using hab

theorem real_tanh_image_Icc (a b : ℝ) :
    Real.tanh '' Icc a b = Icc (Real.tanh a) (Real.tanh b) := by
  by_cases hab : a ≤ b
  · exact ContinuousOn.image_Icc_of_monotoneOn hab
      ((continuous_iff_continuousAt.mpr (fun u => (analyticAt_real_tanh u).continuousAt)).continuousOn)
      (real_tanh_strictMono.monotone.monotoneOn _)
  · simp only [Icc_eq_empty_of_lt (lt_of_not_ge hab), image_empty,
      Icc_eq_empty_of_lt (real_tanh_strictMono (lt_of_not_ge hab))]

theorem image_tanh_zero_set (f : ℝ → ℝ) (a b : ℝ) :
    Real.tanh '' {u | u ∈ Icc a b ∧ f (Real.tanh u) = 0} =
      {x | x ∈ Icc (Real.tanh a) (Real.tanh b) ∧ f x = 0} := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨⟨real_tanh_strictMono.monotone hu.1.1,
      real_tanh_strictMono.monotone hu.1.2⟩,hu.2⟩
  · rintro ⟨hx,hz⟩
    rw [← real_tanh_image_Icc a b] at hx
    obtain ⟨u,hu,he⟩ := hx
    exact ⟨u,⟨hu,he.symm ▸ hz⟩,he⟩

theorem gaussianRegularProcess_powerSeries_ae :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ u : ℝ,
      gaussianRegularProcess u ω = (Real.cosh u)⁻¹ * gaussianPowerSeries ω (Real.tanh u) := by
  filter_upwards [gaussianRegularProcess_ae_path,gaussianAnalyticProcess_powerSeries_ae] with ω he hs
  exact fun u => (he u).trans (hs u)

theorem gaussianRegularProcess_zero_iff_powerSeries_ae :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ u : ℝ,
      gaussianRegularProcess u ω = 0 ↔ gaussianPowerSeries ω (Real.tanh u) = 0 := by
  filter_upwards [gaussianRegularProcess_powerSeries_ae] with ω hω
  intro u
  rw [hω u,mul_eq_zero]
  simp only [inv_eq_zero, (Real.cosh_pos u).ne', false_or]

theorem gaussianIntervalZeroCount_ae_powerSeries :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ a b : ℝ,
      gaussianIntervalZeroCount a b ω =
        {x | x ∈ Icc (Real.tanh a) (Real.tanh b) ∧ gaussianPowerSeries ω x = 0}.ncard := by
  filter_upwards [gaussianRegularProcess_zero_iff_powerSeries_ae] with ω hω
  intro a b
  simp only [gaussianIntervalZeroCount,hω]
  rw [← image_tanh_zero_set (gaussianPowerSeries ω) a b]
  exact (ncard_image_of_injective _ Real.tanh_injective).symm

theorem aemeasurable_gaussianPowerSeries_zero_count (a b : ℝ)
    (ha : a ∈ Ioo (-1) 1) (hb : b ∈ Ioo (-1) 1) :
    AEMeasurable (fun ω => {x | x ∈ Icc a b ∧ gaussianPowerSeries ω x = 0}.ncard)
      gaussianCoefficientMeasure := by
  apply (measurable_gaussianIntervalZeroCount (Real.artanh a) (Real.artanh b)).aemeasurable.congr
  filter_upwards [gaussianIntervalZeroCount_ae_powerSeries] with ω hω
  simpa only [Real.tanh_artanh ha,Real.tanh_artanh hb] using
    hω (Real.artanh a) (Real.artanh b)

end KacLimitSet2611
