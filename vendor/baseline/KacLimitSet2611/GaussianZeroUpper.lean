import KacLimitSet2611.GaussianZeroLaplace
import KacLimitSet2611.BoundaryIdentityLimsup

/-! The existing conditional upper endpoint now applies to the actual measurable
Gaussian zero counts. Positive-tilt integrability and the squared generating
identity remain explicit premises. The zero-tilt case is discharged here. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace KacLimitSet2611

theorem gaussianZeroCount_square_identity_zero (L : ℝ) :
    (mgf (gaussianZeroCount L) gaussianCoefficientMeasure 0)^2 =
      whFredholmKernelSeries L (Real.exp (2*0)-1) *
        whBoundaryFactor L (Real.exp 0) (Real.exp_pos 0) := by
  simp only [mgf_zero,mul_zero,Real.exp_zero,sub_self,
    whFredholmKernelSeries_zero_tilt,whBoundaryFactor_one,one_pow,mul_one]

theorem gaussianZeroCount_ae_limsup_le_critical_conditional
    (hint : ∀ θ : ℝ, 0 < θ → ∀ᶠ L in atTop,
      Integrable (fun ω => Real.exp (θ*gaussianZeroCount L ω)) gaussianCoefficientMeasure)
    (hid : ∀ θ : ℝ, 0 < θ → ∀ᶠ L in atTop,
      (mgf (gaussianZeroCount L) gaussianCoefficientMeasure θ)^2 =
        whFredholmKernelSeries L (Real.exp (2*θ)-1) *
          whBoundaryFactor L (Real.exp θ) (Real.exp_pos θ)) :
    ∀ᵐ ω ∂gaussianCoefficientMeasure,
      limsup (fun n : ℕ => gaussianZeroCount (Real.log n) ω/Real.log n) atTop ≤ kacCriticalLevel := by
  apply ae_limsup_le_critical_of_boundary_identity gaussianZeroCount
  · filter_upwards with ω
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_nonneg (gaussianZeroCount_nonneg _ ω)
      (Real.log_nonneg (by exact_mod_cast hn))
  · intro θ hθ
    rcases eq_or_lt_of_le hθ with h | h
    · subst θ
      exact Eventually.of_forall (fun L => integrable_exp_gaussianZeroCount_nonpos L 0 le_rfl)
    · exact hint θ h
  · intro θ hθ
    rcases eq_or_lt_of_le hθ with h | h
    · subst θ
      exact Eventually.of_forall gaussianZeroCount_square_identity_zero
    · exact hid θ h

theorem originalGaussianZeroCount_ae_limsup_le_critical_conditional
    (hint : ∀ θ : ℝ, 0 < θ → ∀ᶠ L in atTop,
      Integrable (fun ω => Real.exp (θ*gaussianZeroCount L ω)) gaussianCoefficientMeasure)
    (hid : ∀ θ : ℝ, 0 < θ → ∀ᶠ L in atTop,
      (mgf (gaussianZeroCount L) gaussianCoefficientMeasure θ)^2 =
        whFredholmKernelSeries L (Real.exp (2*θ)-1) *
          whBoundaryFactor L (Real.exp θ) (Real.exp_pos θ)) :
    ∀ᵐ ω ∂gaussianCoefficientMeasure,
      limsup (fun n : ℕ =>
        ({u | u ∈ Set.Icc 0 (Real.log n) ∧ gaussianAnalyticProcess u ω = 0}.ncard : ℝ)
          / Real.log n) atTop ≤ kacCriticalLevel := by
  filter_upwards [gaussianZeroCount_ae_limsup_le_critical_conditional hint hid,
    gaussianZeroCount_ae_original] with ω hu he
  simpa only [he] using hu

end KacLimitSet2611
