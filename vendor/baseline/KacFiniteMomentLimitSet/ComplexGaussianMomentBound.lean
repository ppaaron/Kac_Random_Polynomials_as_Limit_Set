import KacFiniteMomentLimitSet.GaussianAbsoluteMomentBound
import KacFiniteMomentLimitSet.ComplexGaussianWeightedSeries

set_option autoImplicit false

open MeasureTheory ProbabilityTheory KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem complex_norm_power_le_part_sum (z : ℂ) (n : ℕ) :
    ‖z‖ ^ n ≤ (2 : ℝ) ^ n * (|z.re| ^ n + |z.im| ^ n) := by
  rcases le_total |z.re| |z.im| with h | h
  · have hNorm : ‖z‖ ≤ 2 * |z.im| := (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith only [h])
    calc
      _ ≤ (2 * |z.im|) ^ n := pow_le_pow_left₀ (norm_nonneg _) hNorm n
      _ = (2 : ℝ) ^ n * |z.im| ^ n := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) n)) (by positivity)
  · have hNorm : ‖z‖ ≤ 2 * |z.re| := (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith only [h])
    calc
      _ ≤ (2 * |z.re|) ^ n := pow_le_pow_left₀ (norm_nonneg _) hNorm n
      _ = (2 : ℝ) ^ n * |z.re| ^ n := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) n)) (by positivity)

theorem complexGaussianWeightedSeries_norm_power_moment {a : ℕ → ℂ}
    (ha : Summable (fun n => ‖a n‖)) {V : ℝ} (hV : (∑' n, ‖a n‖ ^ 2) ≤ V) (n : ℕ) :
    Integrable (fun sample => ‖complexGaussianWeightedSeries a sample‖ ^ n) gaussianCoefficientMeasure ∧
      (∫ sample, ‖complexGaussianWeightedSeries a sample‖ ^ n ∂gaussianCoefficientMeasure) ≤
        4 * (2 : ℝ) ^ n * (n.factorial : ℝ) * Real.exp (V / 2) := by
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
  obtain ⟨hReInt, hReBound⟩ := centered_real_gaussian_absolute_moment_bound
    (gaussianWeightedSeriesL2_hasGaussianLaw hRe) (gaussianWeightedSeriesL2_mean hRe) hReVar n
  obtain ⟨hImInt, hImBound⟩ := centered_real_gaussian_absolute_moment_bound
    (gaussianWeightedSeriesL2_hasGaussianLaw hIm) (gaussianWeightedSeriesL2_mean hIm) hImVar n
  let Z (sample : ℕ → ℝ) : ℂ :=
    (gaussianWeightedSeriesL2 (fun j => (a j).re) sample : ℂ) +
      Complex.I * (gaussianWeightedSeriesL2 (fun j => (a j).im) sample : ℂ)
  have hPoint (sample : ℕ → ℝ) : ‖Z sample‖ ^ n ≤ (2 : ℝ) ^ n *
      (|gaussianWeightedSeriesL2 (fun j => (a j).re) sample| ^ n +
       |gaussianWeightedSeriesL2 (fun j => (a j).im) sample| ^ n) := by
    simpa only [Z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      one_mul, zero_add] using complex_norm_power_le_part_sum (Z sample) n
  have hEnv := (hReInt.add hImInt).const_mul ((2 : ℝ) ^ n)
  have hZMeas : Measurable (fun sample => ‖Z sample‖ ^ n) := by
    dsimp only [Z]
    fun_prop
  have hZInt : Integrable (fun sample => ‖Z sample‖ ^ n) gaussianCoefficientMeasure :=
    hEnv.mono' hZMeas.aestronglyMeasurable (ae_of_all _ (fun sample => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) n)]
      exact hPoint sample))
  have hInt := integral_mono hZInt hEnv hPoint
  simp only [Pi.add_apply] at hInt
  rw [integral_const_mul, integral_add hReInt hImInt] at hInt
  have hAE : (fun sample => ‖complexGaussianWeightedSeries a sample‖ ^ n) =ᵐ[gaussianCoefficientMeasure]
      (fun sample => ‖Z sample‖ ^ n) := by
    filter_upwards [complexGaussianWeightedSeries_ae_eq_parts ha] with sample hsample
    exact congrArg (fun z : ℂ => ‖z‖ ^ n) hsample
  refine ⟨hZInt.congr hAE.symm, ?_⟩
  rw [integral_congr_ae hAE]
  calc
    _ ≤ _ := hInt
    _ ≤ (2 : ℝ) ^ n * ((2 * (n.factorial : ℝ) * Real.exp (V / 2)) +
        (2 * (n.factorial : ℝ) * Real.exp (V / 2))) :=
      mul_le_mul_of_nonneg_left (add_le_add hReBound hImBound) (by positivity)
    _ = _ := by ring

end KacFiniteMomentLimitSet
