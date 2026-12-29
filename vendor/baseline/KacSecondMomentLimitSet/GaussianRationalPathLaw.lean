import KacSecondMomentLimitSet.GaussianRationalPathEvents
import KacLimitSet2611.GaussianStationaryCounts

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set KacLimitSet2611

namespace KacSecondMomentLimitSet

theorem gaussian_regular_path_map_reflect_translate (c : ℝ) :
    gaussianCoefficientMeasure.map (fun g t => gaussianRegularProcess (c-t) g) =
      gaussianCoefficientMeasure.map (fun g t => gaussianRegularProcess t g) := by
  apply gaussian_process_map_eq_of_mean_covariance
    (gaussianRegularProcess_isGaussian.comp_right (fun t => c-t)) gaussianRegularProcess_isGaussian
    (fun t => measurable_gaussianRegularProcess (c-t)) measurable_gaussianRegularProcess
  · intro t
    simp only [Function.comp_apply,gaussianRegularProcess_mean]
  · intro s t
    simp only [Function.comp_apply,gaussianRegularProcess_covariance,sechCovariance]
    rw [show (c-s)-(c-t) = -(s-t) by ring,Real.cosh_neg]

theorem gaussian_translated_rational_path_preserving (c : ℝ) :
    MeasurePreserving (fun g (q : ℚ) => gaussianRegularProcess ((q : ℝ)+c) g)
      gaussianCoefficientMeasure gaussianRationalPathMeasure := by
  have hM : Measurable (fun (g : ℕ → ℝ) (q : ℚ) => gaussianRegularProcess ((q : ℝ)+c) g) :=
    measurable_pi_lambda _ (fun q => measurable_gaussianRegularProcess ((q : ℝ)+c))
  refine ⟨hM,?_⟩
  have hRestrict : Measurable (fun f : ℝ → ℝ => fun q : ℚ => f (q : ℝ)) :=
    measurable_pi_lambda _ (fun q => measurable_pi_apply (q : ℝ))
  have h := congrArg (Measure.map (fun f : ℝ → ℝ => fun q : ℚ => f (q : ℝ))) (gaussianRegularProcess_map_translate c)
  rw [Measure.map_map hRestrict (measurable_pi_lambda _ (fun t => measurable_gaussianRegularProcess (t+c))),
    Measure.map_map hRestrict (measurable_pi_lambda _ measurable_gaussianRegularProcess)] at h
  exact h

theorem gaussian_reflected_rational_path_preserving (c : ℝ) :
    MeasurePreserving (fun g (q : ℚ) => gaussianRegularProcess (c-(q : ℝ)) g)
      gaussianCoefficientMeasure gaussianRationalPathMeasure := by
  have hM : Measurable (fun (g : ℕ → ℝ) (q : ℚ) => gaussianRegularProcess (c-(q : ℝ)) g) :=
    measurable_pi_lambda _ (fun q => measurable_gaussianRegularProcess (c-(q : ℝ)))
  refine ⟨hM,?_⟩
  have hRestrict : Measurable (fun f : ℝ → ℝ => fun q : ℚ => f (q : ℝ)) :=
    measurable_pi_lambda _ (fun q => measurable_pi_apply (q : ℝ))
  have h := congrArg (Measure.map (fun f : ℝ → ℝ => fun q : ℚ => f (q : ℝ))) (gaussian_regular_path_map_reflect_translate c)
  rw [Measure.map_map hRestrict (measurable_pi_lambda _ (fun t => measurable_gaussianRegularProcess (c-t))),
    Measure.map_map hRestrict (measurable_pi_lambda _ measurable_gaussianRegularProcess)] at h
  exact h

end KacSecondMomentLimitSet
