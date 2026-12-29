import KacChapterSeven.Escape

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open VectorFourier

def gaussianMixture (ν : Measure ℝ) (x : ℝ) : ℝ := ∫ y, gaussianPDFReal y 1 x ∂ν

theorem gaussianMixture_nn (ν : Measure ℝ) (x : ℝ) : 0 ≤ gaussianMixture ν x :=
  integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _

theorem gaussianMixture_density (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Measure.conv (gaussianReal 0 1) ν =
      volume.withDensity (fun x => ENNReal.ofReal (gaussianMixture ν x)) := by
  have hint (x : ℝ) : Integrable (fun y : ℝ => gaussianPDFReal y 1 x) ν := by
    refine Integrable.of_bound (by unfold gaussianPDFReal; fun_prop) (√(2 * π))⁻¹
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
  have he (x : ℝ) : ENNReal.ofReal (gaussianMixture ν x) = ∫⁻ y, gaussianPDF y 1 x ∂ν :=
    ofReal_integral_eq_lintegral_ofReal (hint x)
      (ae_of_all _ fun _ => gaussianPDFReal_nonneg _ _ _)
  rw [Measure.conv_comm]
  ext s hs
  rw [withDensity_apply _ hs, Measure.conv, Measure.map_apply (by fun_prop) hs,
    Measure.prod_apply ((show Measurable (fun z : ℝ × ℝ => z.1+z.2) by fun_prop) hs)]
  simp_rw [he]
  rw [lintegral_lintegral_swap (f := fun x y => gaussianPDF y 1 x) (by
    unfold Function.uncurry gaussianPDF gaussianPDFReal; fun_prop)]
  apply lintegral_congr
  intro y
  change gaussianReal 0 1 ((fun x => y+x) ⁻¹' s) = _
  rw [← Measure.map_apply (show Measurable (fun x : ℝ => y+x) by fun_prop) hs,
    gaussianReal_map_const_add, zero_add, gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply _ hs]

def twistedTransform (ν : Measure ℝ) (x : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp (↑(t*x) * Complex.I) * charFun ν (-t) ∂gaussianReal 0 1

theorem twistedTransform_smooth (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (twistedTransform ν) := by
  let f := fun t : ℝ => charFun ν (-t)
  have hi (k : ℕ) (_ : (k : ENat) ≤ ⊤) :
      Integrable (fun t : ℝ => ‖t‖^k * ‖f t‖) (gaussianReal 0 1) := by
    have hg : Integrable (fun t : ℝ => ‖t‖^k) (gaussianReal 0 1) :=
      (IsGaussian.memLp_id (gaussianReal 0 1) (k : ℝ≥0∞) (by finiteness)).integrable_norm_pow'
    refine hg.mono' (by unfold f; fun_prop) (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (norm_charFun_le_one _)
  have ht := contDiff_fourierIntegral (innerSL ℝ (E := ℝ)) hi
  let w := fun x : ℝ => -(2 * π)⁻¹ * x
  have hw : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) w := by unfold w; fun_prop
  convert ht.comp hw using 1
  funext x
  unfold twistedTransform
  simp only [Function.comp_apply, fourierIntegral, ContinuousLinearMap.toLinearMap₁₂_apply]
  apply integral_congr_ae
  filter_upwards with t
  dsimp [w, f]
  congr 4
  change t*x = 2*π * (- ((-(2*π)⁻¹*x) * t))
  field_simp [Real.pi_ne_zero]

theorem twistedTransform_re (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    (twistedTransform ν x).re = ∫ y, Real.exp (-(x-y)^2/2) ∂ν := by
  let μ := ν.map (fun y => x-y)
  have hm : Measurable (fun y : ℝ => x-y) := by fun_prop
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hm.aemeasurable
  have hf (t : ℝ) : charFun μ t = Complex.exp (↑(t*x)*Complex.I) * charFun ν (-t) := by
    rw [show μ = (ν.map ((-1:ℝ)*·)).map (x+·) by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      simp only [μ, Function.comp_def, neg_one_mul, sub_eq_add_neg],
      charFun_map_const_add, charFun_map_mul, neg_one_mul, mul_comm]
    rw [show inner ℝ x t = t*x by rfl]
  have hi : Integrable (charFun μ) (gaussianReal 0 1) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ norm_charFun_le_one)
  have he := gaussian_kernel_identity μ
  rw [integral_map hm.aemeasurable (by fun_prop)] at he
  rw [he]
  unfold twistedTransform
  simp_rw [← hf]
  exact (integral_re hi).symm

theorem gaussianMixture_smooth (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (gaussianMixture ν) := by
  have he : gaussianMixture ν = fun x => (√(2*π))⁻¹ * (twistedTransform ν x).re := by
    funext x
    rw [twistedTransform_re, ← integral_const_mul]
    simp [gaussianMixture, gaussianPDFReal]
  rw [he]
  exact contDiff_const.mul (Complex.reCLM.contDiff.comp (twistedTransform_smooth ν))

end KacChapterSeven
