import KacLimitSet2611.GaussianRegression
import KacLimitSet2611.GaussianFiniteCovarianceLaw

/-! The actual Gaussian regression residual has the law of the original process
multiplied by the full product of tanh factors. This is equality on the product
measurable space of paths. -/

open MeasureTheory ProbabilityTheory

namespace KacLimitSet2611

theorem gaussianRegression_map_eq_factored (s : List ℝ) (hs : s.Nodup) :
    gaussianCoefficientMeasure.map (fun ω u => gaussianRegression s u ω) =
      gaussianCoefficientMeasure.map (fun ω u =>
        sechRegressionFactor s u * gaussianRegularProcess u ω) := by
  have hG : IsGaussianProcess
      (fun u ω => sechRegressionFactor s u * gaussianRegularProcess u ω) gaussianCoefficientMeasure := by
    simpa only [smul_eq_mul] using
      gaussianRegularProcess_isGaussian.smul (sechRegressionFactor s)
  apply gaussian_process_map_eq_of_mean_covariance (gaussianRegression_isGaussian s) hG
    (measurable_gaussianRegression s) (fun u => measurable_const.mul (measurable_gaussianRegularProcess u))
  · intro u
    have hm : (∫ ω, gaussianRegularProcess u ω ∂gaussianCoefficientMeasure) = 0 := by
      rw [← integral_congr_ae (gaussianSechL2_ae_regular u)]
      exact gaussianSechProcess_mean u
    rw [gaussianRegression_mean, integral_const_mul, hm, mul_zero]
  · intro u v
    rw [gaussianRegression_covariance s hs, covariance_const_mul_left, covariance_const_mul_right,
      gaussianRegularProcess_covariance]
    ring

end KacLimitSet2611
