import KacLimitSet2611.SmoothCDFCutoff
import KacLimitSet2611.GaussianCDFSlopes
import KacLimitSet2611.BoundedConvolutionReplacement

/-! Smooth test comparison implies a distribution-function comparison
against a normal law, with an explicit smoothing error. -/
open MeasureTheory ProbabilityTheory Set

namespace KacLimitSet2611

theorem integral_smoothCDFCutoff_sandwich
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℝ) {e : ℝ} (he : 0 < e) :
    cdf μ z≤(∫ x,smoothCDFCutoff z e x ∂μ) ∧
      (∫ x,smoothCDFCutoff z e x ∂μ)≤cdf μ (z+e) := by
  let f := smoothCDFCutoff z e
  let E (y : ℝ) := (Iic y).indicator (fun _ : ℝ => (1:ℝ))
  have hf : Measurable f := (contDiff_smoothCDFCutoff z e 0).continuous.measurable
  have hInt : Integrable f μ := integrable_bounded_real hf (fun x => by
    rw [abs_of_nonneg (smoothCDFCutoff_bounds z e x).1]
    exact (smoothCDFCutoff_bounds z e x).2)
  have hE (y : ℝ) : Integrable (E y) μ := (integrable_const _).indicator measurableSet_Iic
  have hE' (y : ℝ) : (∫ x,E y x ∂μ)=cdf μ y := by
    unfold E
    rw [integral_indicator measurableSet_Iic,integral_const,cdf_eq_real,smul_eq_mul,mul_one,
      measureReal_restrict_apply MeasurableSet.univ,univ_inter]
  change cdf μ z≤(∫ x,f x ∂μ)∧(∫ x,f x ∂μ)≤cdf μ (z+e)
  rw [←hE',←hE']
  constructor
  · apply integral_mono (hE z) hInt
    intro x
    by_cases hx : x∈Iic z
    · simp only [E,Set.indicator_of_mem hx]
      exact (smoothCDFCutoff_one_of_le he hx).ge
    · simp only [E,Set.indicator_of_notMem hx]
      exact (smoothCDFCutoff_bounds z e x).1
  · apply integral_mono hInt (hE (z+e))
    intro x
    by_cases hx : x∈Iic (z+e)
    · simp only [E,Set.indicator_of_mem hx]
      exact (smoothCDFCutoff_bounds z e x).2
    · simp only [E,Set.indicator_of_notMem hx]
      exact (smoothCDFCutoff_zero_of_le he (le_of_lt (lt_of_not_ge hx))).le

theorem abs_cdf_sub_gaussian_le_of_smoothCDFCutoff_gap
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {e D : ℝ} (he : 0 < e)
    (hGap : ∀ z : ℝ, |(∫ x,smoothCDFCutoff z e x ∂μ)-
      (∫ x,smoothCDFCutoff z e x ∂gaussianReal 0 1)|≤D) (z : ℝ) :
    |cdf μ z-cdf (gaussianReal 0 1) z| ≤ standardGaussianDensityPeak*e+D := by
  let G := gaussianReal 0 1
  have hGUpper := integral_smoothCDFCutoff_sandwich G z he
  have hμUpper := integral_smoothCDFCutoff_sandwich μ z he
  have hcmpUpper := (abs_le.mp (hGap z)).2
  have up := cdf_standardGaussian_sub_le (show z≤z+e by linarith only [he])
  rw [show z+e-z=e by ring] at up
  have hGLower := integral_smoothCDFCutoff_sandwich G (z-e) he
  have hμLower := integral_smoothCDFCutoff_sandwich μ (z-e) he
  have hcmpLower := (abs_le.mp (hGap (z-e))).1
  rw [sub_add_cancel] at hμLower
  have lo := cdf_standardGaussian_sub_le (show z-e≤z by linarith only [he])
  rw [show z-(z-e)=e by ring] at lo
  apply abs_le.mpr
  exact ⟨by linarith only [hGLower.1,hμLower.2,hcmpLower,lo],
    by linarith only [hGUpper.2,hμUpper.1,hcmpUpper,up]⟩

end KacLimitSet2611

