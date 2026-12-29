import KacSecondMomentLimitSet.GaussianPositiveInterval

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set KacLimitSet2611
open scoped Topology

namespace KacSecondMomentLimitSet

theorem gaussian_regular_path_map_neg :
    gaussianCoefficientMeasure.map (fun g t => -gaussianRegularProcess t g) =
      gaussianCoefficientMeasure.map (fun g t => gaussianRegularProcess t g) := by
  have hG : IsGaussianProcess (fun t g => -gaussianRegularProcess t g) gaussianCoefficientMeasure := by
    simpa only [smul_eq_mul, neg_one_mul] using gaussianRegularProcess_isGaussian.smul (fun _ => (-1 : ℝ))
  apply gaussian_process_map_eq_of_mean_covariance hG gaussianRegularProcess_isGaussian
    (fun t => (measurable_gaussianRegularProcess t).neg) measurable_gaussianRegularProcess
  · intro t
    rw [integral_neg, gaussianRegularProcess_mean, neg_zero]
  · intro s t
    change covariance (-gaussianRegularProcess s) (-gaussianRegularProcess t) gaussianCoefficientMeasure = _
    rw [covariance_neg_left, covariance_neg_right, neg_neg]

theorem pathGridZeroCount_neg (a b : ℝ) (f : ℝ → ℝ) :
    pathGridZeroCount a b (fun t => -f t) = pathGridZeroCount a b f := by
  simp only [pathGridZeroCount, pathGridSignCount, neg_mul_neg]

def gaussianNegativeInterval (a b : ℝ) : Set (ℕ → ℝ) :=
  {g | gaussianIntervalZeroCount a b g = 0 ∧ gaussianRegularProcess a g < 0}

theorem measurableSet_gaussianNegativeInterval (a b : ℝ) : MeasurableSet (gaussianNegativeInterval a b) :=
  (measurableSet_eq_fun (measurable_gaussianIntervalZeroCount a b) measurable_const).inter
    (measurableSet_lt (measurable_gaussianRegularProcess a) measurable_const)

theorem gaussian_positive_negative_interval_probability {a b : ℝ} (hab : a < b) :
    gaussianCoefficientMeasure.real (gaussianPositiveInterval a b) =
      gaussianCoefficientMeasure.real (gaussianNegativeInterval a b) := by
  let A : Set (ℝ → ℝ) := {f | pathGridZeroCount a b f = 0 ∧ 0 < f a}
  have hA : MeasurableSet A :=
    (measurableSet_eq_fun (measurable_pathGridZeroCount a b) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_pi_apply a))
  let P (g : ℕ → ℝ) (t : ℝ) := gaussianRegularProcess t g
  let Q (g : ℕ → ℝ) (t : ℝ) := -gaussianRegularProcess t g
  have hP : Measurable P := measurable_pi_lambda _ measurable_gaussianRegularProcess
  have hQ : Measurable Q := measurable_pi_lambda _ (fun t => (measurable_gaussianRegularProcess t).neg)
  have hPos : P ⁻¹' A =ᵐ[gaussianCoefficientMeasure] gaussianPositiveInterval a b := by
    filter_upwards [pathGridZeroCount_eq_gaussianIntervalZeroCount_ae hab] with g hg
    apply propext
    change (pathGridZeroCount a b (P g) = 0 ∧ 0 < gaussianRegularProcess a g) ↔ _
    rw [hg]
    rfl
  have hNeg : Q ⁻¹' A =ᵐ[gaussianCoefficientMeasure] gaussianNegativeInterval a b := by
    filter_upwards [pathGridZeroCount_eq_gaussianIntervalZeroCount_ae hab] with g hg
    apply propext
    change (pathGridZeroCount a b (fun t => -gaussianRegularProcess t g) = 0 ∧ 0 < -gaussianRegularProcess a g) ↔ _
    rw [pathGridZeroCount_neg, hg]
    simp only [neg_pos]
    rfl
  have hProb : (gaussianCoefficientMeasure.map Q).real A = (gaussianCoefficientMeasure.map P).real A :=
    congrArg (fun μ : Measure (ℝ → ℝ) => μ.real A) gaussian_regular_path_map_neg
  rw [map_measureReal_apply hQ hA, map_measureReal_apply hP hA,
    measureReal_congr hPos, measureReal_congr hNeg] at hProb
  exact hProb.symm

end KacSecondMomentLimitSet
