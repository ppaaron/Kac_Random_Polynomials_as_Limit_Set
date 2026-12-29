import KacFiniteMomentLimitSet.ComplexGaussianMomentBound

set_option autoImplicit false

open MeasureTheory ProbabilityTheory KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem centered_real_gaussian_absolute_exponential_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {V : ℝ}
    (hX : HasGaussianLaw X μ) (hMean : (∫ sample, X sample ∂μ) = 0)
    (hVar : variance X μ ≤ V) :
    Integrable (fun sample => Real.exp |X sample|) μ ∧
      (∫ sample, Real.exp |X sample| ∂μ) ≤ 2 * Real.exp (V / 2) := by
  obtain ⟨hInt, hBound⟩ := real_gaussian_absolute_exponential (centered_real_gaussian_hasLaw hX hMean)
  rw [Real.coe_toNNReal _ (variance_nonneg X μ)] at hBound
  exact ⟨hInt, hBound.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [hVar])) (by norm_num))⟩

theorem complex_norm_exponential_le_part_sum (z : ℂ) :
    Real.exp (‖z‖ / 2) ≤ Real.exp |z.re| + Real.exp |z.im| := by
  rcases le_total |z.re| |z.im| with h | h
  · have hNorm : ‖z‖ ≤ 2 * |z.im| := (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith only [h])
    exact (Real.exp_le_exp.mpr (by linarith only [hNorm])).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  · have hNorm : ‖z‖ ≤ 2 * |z.re| := (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith only [h])
    exact (Real.exp_le_exp.mpr (by linarith only [hNorm])).trans (le_add_of_nonneg_right (Real.exp_pos _).le)

theorem complexGaussianWeightedSeries_absolute_exponential {a : ℕ → ℂ}
    (ha : Summable (fun n => ‖a n‖)) {V : ℝ} (hV : (∑' n, ‖a n‖ ^ 2) ≤ V) :
    Integrable (fun sample => Real.exp (‖complexGaussianWeightedSeries a sample‖ / 2)) gaussianCoefficientMeasure ∧
      (∫ sample, Real.exp (‖complexGaussianWeightedSeries a sample‖ / 2) ∂gaussianCoefficientMeasure) ≤
        4 * Real.exp (V / 2) := by
  have hRe := complex_weight_real_summable ha
  have hIm := complex_weight_imaginary_summable ha
  have hSquare := summable_complex_weight_square ha
  have hReTerm (j : ℕ) : (a j).re ^ 2 ≤ ‖a j‖ ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (a j)) 2
  have hImTerm (j : ℕ) : (a j).im ^ 2 ≤ ‖a j‖ ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (a j)) 2
  have hReVar : variance (gaussianWeightedSeriesL2 (fun j => (a j).re)) gaussianCoefficientMeasure ≤ V := by
    rw [gaussianWeightedSeriesL2_variance hRe]
    exact ((hSquare.of_nonneg_of_le (fun _ => sq_nonneg _) hReTerm).tsum_le_tsum hReTerm hSquare).trans hV
  have hImVar : variance (gaussianWeightedSeriesL2 (fun j => (a j).im)) gaussianCoefficientMeasure ≤ V := by
    rw [gaussianWeightedSeriesL2_variance hIm]
    exact ((hSquare.of_nonneg_of_le (fun _ => sq_nonneg _) hImTerm).tsum_le_tsum hImTerm hSquare).trans hV
  obtain ⟨hReInt, hReBound⟩ := centered_real_gaussian_absolute_exponential_bound
    (gaussianWeightedSeriesL2_hasGaussianLaw hRe) (gaussianWeightedSeriesL2_mean hRe) hReVar
  obtain ⟨hImInt, hImBound⟩ := centered_real_gaussian_absolute_exponential_bound
    (gaussianWeightedSeriesL2_hasGaussianLaw hIm) (gaussianWeightedSeriesL2_mean hIm) hImVar
  let Z (sample : ℕ → ℝ) : ℂ :=
    (gaussianWeightedSeriesL2 (fun j => (a j).re) sample : ℂ) +
      Complex.I * (gaussianWeightedSeriesL2 (fun j => (a j).im) sample : ℂ)
  have hPoint (sample : ℕ → ℝ) : Real.exp (‖Z sample‖ / 2) ≤
      Real.exp |gaussianWeightedSeriesL2 (fun j => (a j).re) sample| +
        Real.exp |gaussianWeightedSeriesL2 (fun j => (a j).im) sample| := by
    simpa only [Z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      one_mul, zero_add] using complex_norm_exponential_le_part_sum (Z sample)
  have hEnv := hReInt.add hImInt
  have hZMeas : Measurable (fun sample => Real.exp (‖Z sample‖ / 2)) := by dsimp only [Z]; fun_prop
  have hZInt : Integrable (fun sample => Real.exp (‖Z sample‖ / 2)) gaussianCoefficientMeasure :=
    hEnv.mono' hZMeas.aestronglyMeasurable (ae_of_all _ (fun sample => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hPoint sample))
  have hInt := integral_mono hZInt hEnv hPoint
  simp only [Pi.add_apply] at hInt
  rw [integral_add hReInt hImInt] at hInt
  have hAE : (fun sample => Real.exp (‖complexGaussianWeightedSeries a sample‖ / 2)) =ᵐ[gaussianCoefficientMeasure]
      (fun sample => Real.exp (‖Z sample‖ / 2)) := by
    filter_upwards [complexGaussianWeightedSeries_ae_eq_parts ha] with sample hsample
    exact congrArg (fun z : ℂ => Real.exp (‖z‖ / 2)) hsample
  refine ⟨hZInt.congr hAE.symm, ?_⟩
  rw [integral_congr_ae hAE]
  exact hInt.trans (by linarith only [hReBound, hImBound])

end KacFiniteMomentLimitSet
