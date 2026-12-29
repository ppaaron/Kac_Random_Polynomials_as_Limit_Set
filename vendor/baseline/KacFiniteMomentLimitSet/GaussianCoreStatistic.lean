import KacFiniteMomentLimitSet.GaussianSignedBackwardCounts

set_option autoImplicit false

open MeasureTheory KacLimitSet2611

namespace KacFiniteMomentLimitSet

noncomputable def gaussianSignedCoreCount (a r : ℝ) (n : ℕ) (g : ℤ → ℝ) : ℝ :=
  (gaussianIntervalZeroCount a r (gaussianSignedBackwardCoefficients n 1 g) : ℝ) +
    (gaussianIntervalZeroCount a r (gaussianSignedBackwardCoefficients n (-1) g) : ℝ)

theorem measurable_gaussianSignedCoreCount (a r : ℝ) (n : ℕ) :
    Measurable (gaussianSignedCoreCount a r n) := by
  have h (σ : ℝ) : Measurable (fun g : ℤ → ℝ =>
      (gaussianIntervalZeroCount a r (gaussianSignedBackwardCoefficients n σ g) : ℝ)) := by
    apply (measurable_of_countable (fun j : ℕ => (j : ℝ))).comp
    apply (measurable_gaussianIntervalZeroCount a r).comp
    exact measurable_pi_lambda _ (fun i => measurable_const.mul (measurable_pi_apply _))
  exact (h 1).add (h (-1))

theorem gaussianSignedCoreCount_eq_exterior_ae :
    ∀ᵐ g ∂gaussianBilateralMeasure, ∀ n : ℕ, ∀ a r : ℝ, 0 < a →
      gaussianSignedCoreCount a r n g = (gaussianDegreeExteriorZeroCount n a r g : ℝ) := by
  filter_upwards [gaussianSignedBackwardCoefficients_counts_ae] with g hg
  intro n a r ha
  have h := congrArg (fun j : ℕ => (j : ℝ)) (hg n a r ha)
  simpa only [gaussianSignedCoreCount, Nat.cast_add] using h

end KacFiniteMomentLimitSet
