import KacLimitSet2611.GaussianRegularVersion

/-! A uniform small-ball bound for the actual Gaussian reference process. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KacLimitSet2611

theorem standardGaussian_pdf_le (x : ℝ) :
    gaussianPDFReal 0 1 x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))

theorem standardGaussian_Icc_le (a b : ℝ) (hab : a ≤ b) :
    gaussianReal 0 1 (Icc a b) ≤ ENNReal.ofReal ((b - a) * (Real.sqrt (2 * Real.pi))⁻¹) := by
  rw [gaussianReal_apply_eq_integral _ (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∫ x in Icc a b, (Real.sqrt (2 * Real.pi))⁻¹ := by
      apply setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
        (integrableOn_const (hs := Real.volume_Icc ▸ ENNReal.ofReal_ne_top)) measurableSet_Icc
      exact fun x _ => standardGaussian_pdf_le x
    _ = _ := by
      rw [setIntegral_const, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
      rfl

theorem gaussianRegularProcess_smallBall (u ε : ℝ) (hε : 0 ≤ ε) :
    gaussianCoefficientMeasure {ω | |gaussianRegularProcess u ω| ≤ ε} ≤
      ENNReal.ofReal ((2 * (Real.sqrt (2 * Real.pi))⁻¹) * ε) := by
  have hl := gaussianRegularProcess_standardLaw u
  have he : {ω | |gaussianRegularProcess u ω| ≤ ε} =
      gaussianRegularProcess u ⁻¹' Icc (-ε) ε := by
    ext ω
    change |gaussianRegularProcess u ω| ≤ ε ↔
      -ε ≤ gaussianRegularProcess u ω ∧ gaussianRegularProcess u ω ≤ ε
    exact abs_le
  have hi : MeasurableSet (Icc (-ε) ε) := measurableSet_Icc
  rw [he, ← Measure.map_apply_of_aemeasurable hl.aemeasurable hi, hl.map_eq]
  have he' : (ε - (-ε)) * (Real.sqrt (2 * Real.pi))⁻¹ =
      (2 * (Real.sqrt (2 * Real.pi))⁻¹) * ε := by ring
  rw [← he']
  exact standardGaussian_Icc_le (-ε) ε (by linarith)

end KacLimitSet2611
