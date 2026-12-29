import KacSecondMomentLimitSet.MaskedGaussianAnalytic
import KacSecondMomentLimitSet.ComplexGaussianScaledExponential
import KacSecondMomentLimitSet.RandomAnalyticScaledCircleTail
import KacSecondMomentLimitSet.ComplexKacSquareMass
import KacFiniteMomentLimitSet.GaussianSeriesJointMeasurable
import KacFiniteMomentLimitSet.FilteredComplexScaleGeometry

set_option autoImplicit false

open MeasureTheory Metric Complex KacLimitSet2611 KacFiniteMomentLimitSet Set Filter

namespace KacSecondMomentLimitSet

theorem masked_gaussian_disk_tail (A : Set ℕ) {u R σ : ℝ} (hu : 2 ≤ u)
    (hR : 0 < R) (hR₁ : R ≤ 1/4) (hσ : 0 < σ)
    (hVariance : ∀ θ : ℝ, (∑' j : ℕ, ‖maskedGaussianKacWeight A (circleMap (u : ℂ) R θ) j‖^2) ≤ σ^2)
    (h : ℝ) :
    ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧
      gaussianCoefficientMeasure.real E ≤ (4*Real.exp (1/2 : ℝ))*Real.exp (-h/(4*σ)) ∧
      ∀ g ∉ E, ∀ z : ℂ, ‖z-(u : ℂ)‖ ≤ R/2 → ‖maskedGaussianKacField A g z‖ ≤ h := by
  classical
  have hGeom {z : ℂ} (hz : ‖z-(u : ℂ)‖ ≤ R) : 0 ≤ z.re ∧ |z.im| ≤ 1/4 := by
    have hG := complex_disk_real_geometry hu (hz.trans hR₁)
    exact ⟨hG.1,hG.2.1⟩
  have hCircle (θ : ℝ) : ‖circleMap (u : ℂ) R θ-(u : ℂ)‖ ≤ R :=
    (mem_sphere_iff_norm.mp (circleMap_mem_sphere (u : ℂ) hR.le θ)).le
  have hWeight (j : ℕ) : Measurable (fun θ => maskedGaussianKacWeight A (circleMap (u : ℂ) R θ) j) := by
    by_cases hj : j ∈ A
    · simp only [maskedGaussianKacWeight,if_pos hj]
      apply Continuous.measurable
      apply continuous_iff_continuousAt.mpr
      intro θ
      exact (complex_kac_kernel_analytic (hGeom (hCircle θ)).1 (hGeom (hCircle θ)).2 j).continuousAt.comp
        (continuous_circleMap (u : ℂ) R).continuousAt
    · simp only [maskedGaussianKacWeight,if_neg hj]
      exact measurable_const
  have hSum : ∀ᵐ g ∂gaussianCoefficientMeasure, ∀ θ : ℝ,
      Summable (fun j => maskedGaussianKacWeight A (circleMap (u : ℂ) R θ) j*(g j : ℂ)) := by
    filter_upwards [masked_gaussian_kac_terms_summable_ae] with g hg
    exact fun θ => hg A _ (hGeom (hCircle θ)).1 (hGeom (hCircle θ)).2
  have hJoint := complexGaussianWeightedSeries_joint_aestronglyMeasurable circleAngleMeasure
    (fun θ j => maskedGaussianKacWeight A (circleMap (u : ℂ) R θ) j) hWeight hSum
  have hPath : ∀ᵐ g ∂gaussianCoefficientMeasure,
      AnalyticOnNhd ℂ (maskedGaussianKacField A g) (closedBall (u : ℂ) R) := by
    filter_upwards [masked_gaussian_kac_analytic_ae] with g hg
    intro z hz
    have hzNorm : ‖z-(u : ℂ)‖ ≤ R := by simpa only [mem_closedBall,dist_eq_norm] using hz
    exact hg A z (hGeom hzNorm).1 (hGeom hzNorm).2
  have hMoment (θ : ℝ) : Integrable (fun g => Real.exp
      (‖maskedGaussianKacField A g (circleMap (u : ℂ) R θ)‖/(2*σ))) gaussianCoefficientMeasure ∧
      (∫ g, Real.exp (‖maskedGaussianKacField A g (circleMap (u : ℂ) R θ)‖/(2*σ)) ∂gaussianCoefficientMeasure) ≤
        4*Real.exp (1/2 : ℝ) := by
    apply complex_gaussian_scaled_absolute_exponential _ hσ (hVariance θ)
    have hKernel := complex_kac_kernel_norm_summable (hGeom (hCircle θ)).1 (hGeom (hCircle θ)).2
    exact hKernel.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by
      by_cases hj : j ∈ A <;> simp [maskedGaussianKacWeight,hj] <;> positivity)
  exact random_analytic_scaled_half_disk_norm_tail (maskedGaussianKacField A) (u : ℂ)
    hR hσ hJoint hPath hMoment h

end KacSecondMomentLimitSet
