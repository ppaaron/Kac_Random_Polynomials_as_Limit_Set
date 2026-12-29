import KacFiniteMomentLimitSet.GaussianSublinearWindowTail

set_option autoImplicit false

open MeasureTheory Filter Set KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem gaussian_coefficient_sublinear_window_tail
    (a b : ℕ → ℝ) (hLength : Tendsto (fun j => b j - a j) atTop atTop)
    (hRatio : Tendsto (fun j => (b j - a j) / dyadicLogScale j) atTop (𝓝 0))
    {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 < D) :
    ∀ᶠ j : ℕ in atTop,
      gaussianCoefficientMeasure.real {g | ρ * dyadicLogScale j ≤
        (gaussianIntervalZeroCount (a j) (b j) g : ℝ)} ≤ Real.exp (-(D * dyadicLogScale j)) := by
  filter_upwards [gaussian_sublinear_window_tail a b hLength hRatio hρ hD] with j hj
  let E : Set (ℕ → ℝ) := {g | ρ * dyadicLogScale j ≤ (gaussianIntervalZeroCount (a j) (b j) g : ℝ)}
  have hE : MeasurableSet E := measurableSet_le measurable_const
    ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_gaussianIntervalZeroCount _ _))
  have hB : MeasurePreserving (gaussianBackwardCoefficients (0 : ℤ)) gaussianBilateralMeasure gaussianCoefficientMeasure :=
    ⟨measurable_gaussianBackwardCoefficients _, gaussianBackwardCoefficients_map _⟩
  have hEq := hB.measureReal_preimage hE.nullMeasurableSet
  change gaussianBilateralMeasure.real {G | ρ * dyadicLogScale j ≤
    (gaussianDegreeIntervalZeroCount 0 (a j) (b j) G : ℝ)} = gaussianCoefficientMeasure.real E at hEq
  exact (by simpa only [hEq] using hj 0)

end KacFiniteMomentLimitSet
