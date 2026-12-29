import KacFiniteMomentLimitSet.GaussianWeightedJointLaw

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611
open scoped RealInnerProductSpace

namespace KacFiniteMomentLimitSet

noncomputable def complexGaussianWeightedSeries (a : ℕ → ℂ) (ω : ℕ → ℝ) : ℂ :=
  ∑' n, a n * (ω n : ℂ)

theorem complex_weight_real_summable {a : ℕ → ℂ} (ha : Summable (fun n => ‖a n‖)) :
    Summable (fun n => |(a n).re|) := ha.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => Complex.abs_re_le_norm (a n))

theorem complex_weight_imaginary_summable {a : ℕ → ℂ} (ha : Summable (fun n => ‖a n‖)) :
    Summable (fun n => |(a n).im|) := ha.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => Complex.abs_im_le_norm (a n))

theorem complexGaussianWeightedSeries_ae_eq_parts {a : ℕ → ℂ} (ha : Summable (fun n => ‖a n‖)) :
    complexGaussianWeightedSeries a =ᵐ[gaussianCoefficientMeasure] fun ω =>
      (gaussianWeightedSeriesL2 (fun n => (a n).re) ω : ℂ) +
        Complex.I * (gaussianWeightedSeriesL2 (fun n => (a n).im) ω : ℂ) := by
  filter_upwards [gaussianWeightedSeriesL2_ae_hasSum (complex_weight_real_summable ha),
    gaussianWeightedSeriesL2_ae_hasSum (complex_weight_imaginary_summable ha)] with ω hRe hIm
  have h := (Complex.ofRealCLM.hasSum hRe).add ((Complex.ofRealCLM.hasSum hIm).mul_left Complex.I)
  have hTerm (n : ℕ) : ((a n).re * ω n : ℝ) + Complex.I * (((a n).im * ω n : ℝ) : ℂ) = a n * (ω n : ℂ) := by
    calc
      _ = (((a n).re : ℂ) + ((a n).im : ℂ) * Complex.I) * (ω n : ℂ) := by push_cast; ring
      _ = _ := by rw [Complex.re_add_im]
  have hSum : HasSum (fun n => a n * (ω n : ℂ))
      ((gaussianWeightedSeriesL2 (fun n => (a n).re) ω : ℂ) +
        Complex.I * (gaussianWeightedSeriesL2 (fun n => (a n).im) ω : ℂ)) := by
    convert h using 1
    funext n
    exact (hTerm n).symm
  exact hSum.tsum_eq

theorem summable_complex_weight_square {a : ℕ → ℂ} (ha : Summable (fun n => ‖a n‖)) :
    Summable (fun n => ‖a n‖ ^ 2) := by
  have hProd := ha.mul_of_nonneg ha (fun n => norm_nonneg (a n)) (fun n => norm_nonneg (a n))
  have hDiag : Function.Injective (fun n : ℕ => (n, n)) := fun _ _ h => congrArg Prod.fst h
  simpa only [pow_two] using hProd.comp_injective hDiag

theorem gaussianWeightedSeriesL2_second_moment {a : ℕ → ℝ} (ha : Summable (fun n => |a n|)) :
    (∫ ω, gaussianWeightedSeriesL2 a ω ^ 2 ∂gaussianCoefficientMeasure) = ∑' n, a n ^ 2 := by
  simp only [pow_two, ← l2_inner_eq_integral_mul]
  exact gaussianWeightedSeriesL2_inner ha ha

theorem complexGaussianWeightedSeries_second_moment {a : ℕ → ℂ} (ha : Summable (fun n => ‖a n‖)) :
    Integrable (fun ω => ‖complexGaussianWeightedSeries a ω‖ ^ 2) gaussianCoefficientMeasure ∧
      (∫ ω, ‖complexGaussianWeightedSeries a ω‖ ^ 2 ∂gaussianCoefficientMeasure) = ∑' n, ‖a n‖ ^ 2 := by
  have hRe := complex_weight_real_summable ha
  have hIm := complex_weight_imaginary_summable ha
  have hReSq : Integrable (fun ω => gaussianWeightedSeriesL2 (fun n => (a n).re) ω ^ 2) gaussianCoefficientMeasure :=
    (Lp.memLp _).integrable_sq
  have hImSq : Integrable (fun ω => gaussianWeightedSeriesL2 (fun n => (a n).im) ω ^ 2) gaussianCoefficientMeasure :=
    (Lp.memLp _).integrable_sq
  have hAE : (fun ω => ‖complexGaussianWeightedSeries a ω‖ ^ 2) =ᵐ[gaussianCoefficientMeasure]
      fun ω => gaussianWeightedSeriesL2 (fun n => (a n).re) ω ^ 2 +
        gaussianWeightedSeriesL2 (fun n => (a n).im) ω ^ 2 := by
    filter_upwards [complexGaussianWeightedSeries_ae_eq_parts ha] with ω hω
    rw [hω, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      one_mul, zero_add]
    ring
  refine ⟨(hReSq.add hImSq).congr hAE.symm, ?_⟩
  rw [integral_congr_ae hAE, integral_add hReSq hImSq,
    gaussianWeightedSeriesL2_second_moment hRe, gaussianWeightedSeriesL2_second_moment hIm]
  have hSq := summable_complex_weight_square ha
  have hReSqSum : Summable (fun n => (a n).re ^ 2) := hSq.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun n => by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (a n)) 2)
  have hImSqSum : Summable (fun n => (a n).im ^ 2) := hSq.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun n => by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (a n)) 2)
  rw [← hReSqSum.tsum_add hImSqSum]
  apply tsum_congr
  intro n
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

end KacFiniteMomentLimitSet
