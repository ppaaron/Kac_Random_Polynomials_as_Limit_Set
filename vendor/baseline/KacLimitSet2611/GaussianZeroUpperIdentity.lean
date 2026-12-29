import KacLimitSet2611.GaussianZeroExponentialMoments
import KacLimitSet2611.GaussianZeroUpper

/-! The Gaussian critical upper bound with the squared generating identity
as its sole additional hypothesis. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace KacLimitSet2611

theorem gaussianZeroCount_ae_limsup_le_critical_of_square_identity
    (hid : ∀ θ : ℝ, 0 < θ → ∀ᶠ L in atTop,
      (mgf (gaussianZeroCount L) gaussianCoefficientMeasure θ)^2 =
        whFredholmKernelSeries L (Real.exp (2*θ)-1) *
          whBoundaryFactor L (Real.exp θ) (Real.exp_pos θ)) :
    ∀ᵐ ω ∂gaussianCoefficientMeasure,
      limsup (fun n : ℕ => gaussianZeroCount (Real.log n) ω/Real.log n) atTop ≤ kacCriticalLevel :=
  gaussianZeroCount_ae_limsup_le_critical_conditional
    (fun θ _ => Eventually.of_forall (fun L => integrable_exp_gaussianZeroCount L θ)) hid

theorem originalGaussianZeroCount_ae_limsup_le_critical_of_square_identity
    (hid : ∀ θ : ℝ, 0 < θ → ∀ᶠ L in atTop,
      (mgf (gaussianZeroCount L) gaussianCoefficientMeasure θ)^2 =
        whFredholmKernelSeries L (Real.exp (2*θ)-1) *
          whBoundaryFactor L (Real.exp θ) (Real.exp_pos θ)) :
    ∀ᵐ ω ∂gaussianCoefficientMeasure,
      limsup (fun n : ℕ =>
        ({u | u ∈ Set.Icc 0 (Real.log n) ∧ gaussianAnalyticProcess u ω = 0}.ncard : ℝ)
          / Real.log n) atTop ≤ kacCriticalLevel :=
  originalGaussianZeroCount_ae_limsup_le_critical_conditional
    (fun θ _ => Eventually.of_forall (fun L => integrable_exp_gaussianZeroCount L θ)) hid

end KacLimitSet2611
