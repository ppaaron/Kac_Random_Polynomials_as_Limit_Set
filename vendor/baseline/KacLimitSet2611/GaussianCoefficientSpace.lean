import Mathlib

/-! A concrete countable product of standard Gaussian laws and its coordinate variables.
This is the coefficient space used for the random analytic series, not a postulated
Gaussian process with a prescribed covariance. -/

open MeasureTheory ProbabilityTheory

namespace KacLimitSet2611

noncomputable def gaussianCoefficientMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)

theorem gaussianCoefficientMeasure_probability : IsProbabilityMeasure gaussianCoefficientMeasure := by
  unfold gaussianCoefficientMeasure
  infer_instance

attribute [instance] gaussianCoefficientMeasure_probability

def gaussianCoefficient (n : ℕ) (ω : ℕ → ℝ) : ℝ := ω n

theorem measurable_gaussianCoefficient (n : ℕ) : Measurable (gaussianCoefficient n) :=
  measurable_pi_apply n

theorem gaussianCoefficient_hasLaw (n : ℕ) :
    HasLaw (gaussianCoefficient n) (gaussianReal 0 1) gaussianCoefficientMeasure := by
  refine ⟨(measurable_gaussianCoefficient n).aemeasurable, ?_⟩
  exact Measure.infinitePi_map_eval (fun _ : ℕ => gaussianReal 0 1) n

theorem gaussianCoefficient_independent :
    iIndepFun gaussianCoefficient gaussianCoefficientMeasure := by
  exact iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1)
    (X := fun _ : ℕ => (id : ℝ → ℝ)) (fun _ => measurable_id)

theorem gaussianCoefficient_gaussian (n : ℕ) :
    HasGaussianLaw (gaussianCoefficient n) gaussianCoefficientMeasure :=
  (gaussianCoefficient_hasLaw n).hasGaussianLaw

theorem gaussianCoefficient_memLp (n : ℕ) :
    MemLp (gaussianCoefficient n) 2 gaussianCoefficientMeasure :=
  (gaussianCoefficient_gaussian n).memLp_two

theorem gaussianCoefficient_mean (n : ℕ) :
    (∫ ω, gaussianCoefficient n ω ∂gaussianCoefficientMeasure) = 0 := by
  rw [(gaussianCoefficient_hasLaw n).integral_eq, integral_id_gaussianReal]

theorem gaussianCoefficient_variance (n : ℕ) :
    variance (gaussianCoefficient n) gaussianCoefficientMeasure = 1 := by
  rw [(gaussianCoefficient_hasLaw n).variance_eq, variance_id_gaussianReal]
  rfl

theorem gaussianCoefficient_second_moment (n : ℕ) :
    (∫ ω, (gaussianCoefficient n ω)^2 ∂gaussianCoefficientMeasure) = 1 := by
  rw [← variance_of_integral_eq_zero (gaussianCoefficient_memLp n).aemeasurable
    (gaussianCoefficient_mean n), gaussianCoefficient_variance]

end KacLimitSet2611
