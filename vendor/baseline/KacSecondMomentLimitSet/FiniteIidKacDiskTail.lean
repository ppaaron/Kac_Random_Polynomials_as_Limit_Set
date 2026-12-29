import KacSecondMomentLimitSet.FiniteIidKacField
import KacSecondMomentLimitSet.RandomAnalyticSecondMomentTail
import KacFiniteMomentLimitSet.FilteredComplexScaleGeometry

set_option autoImplicit false

open MeasureTheory Metric Complex Finset KacLimitSet2611 KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

theorem finite_iid_kac_disk_tail {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hM : FiniteSecondMoment ν) (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x^2 ∂ν) = 1)
    (J : Finset ℕ) {σ : ℝ} (hσ : |σ| = 1) {u R V h : ℝ}
    (hu : 2 ≤ u) (hR : 0 < R) (hR₁ : R ≤ 1/4) (hh : 0 < h)
    (hVariance : ∀ θ : ℝ, (∑ j ∈ J, ‖(Complex.cosh (circleMap (u : ℂ) R θ))⁻¹*
      Complex.tanh (circleMap (u : ℂ) R θ)^j‖^2) ≤ V) :
    ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ (iidCoefficientMeasure ν).real E ≤ 4*V/h^2 ∧
      ∀ ξ ∉ E, ∀ z : ℂ, ‖z-(u : ℂ)‖ ≤ R/2 → ‖finiteIidKacField J σ ξ z‖ ≤ h := by
  have hGeom {z : ℂ} (hz : ‖z-(u : ℂ)‖ ≤ R) : 0 ≤ z.re ∧ |z.im| ≤ 1/4 := by
    have h := complex_disk_real_geometry hu (hz.trans hR₁)
    exact ⟨h.1,h.2.1⟩
  have hCircle (θ : ℝ) : ‖circleMap (u : ℂ) R θ-(u : ℂ)‖ ≤ R :=
    (mem_sphere_iff_norm.mp (circleMap_mem_sphere (u : ℂ) hR.le θ)).le
  have hWeight (j : ℕ) : Measurable (fun θ => (Complex.cosh (circleMap (u : ℂ) R θ))⁻¹*
      Complex.tanh (circleMap (u : ℂ) R θ)^j) := by
    apply Continuous.measurable
    apply continuous_iff_continuousAt.mpr
    intro θ
    exact (complex_kac_kernel_analytic (hGeom (hCircle θ)).1 (hGeom (hCircle θ)).2 j).continuousAt.comp
      (continuous_circleMap (u : ℂ) R).continuousAt
  have hJoint : AEStronglyMeasurable (fun p : ℝ × (ℕ → ℝ) => finiteIidKacField J σ p.2 (circleMap (u : ℂ) R p.1))
      (circleAngleMeasure.prod (iidCoefficientMeasure ν)) := by
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_sum
    intro j hj
    have hCoeff : Measurable (fun p : ℝ × (ℕ → ℝ) => σ^j*p.2 j) :=
      measurable_const.mul ((measurable_pi_apply j).comp measurable_snd)
    exact ((hWeight j).comp measurable_fst).mul (Complex.continuous_ofReal.measurable.comp
      hCoeff)
  have hPath : ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      AnalyticOnNhd ℂ (finiteIidKacField J σ ξ) (closedBall (u : ℂ) R) := by
    apply Filter.Eventually.of_forall
    intro ξ z hz
    have hzNorm : ‖z-(u : ℂ)‖ ≤ R := by simpa only [mem_closedBall,dist_eq_norm] using hz
    exact finite_iid_kac_field_analytic J σ ξ (hGeom hzNorm).1 (hGeom hzNorm).2
  have hMoment (θ : ℝ) : Integrable (fun ξ => ‖finiteIidKacField J σ ξ (circleMap (u : ℂ) R θ)‖^2)
      (iidCoefficientMeasure ν) ∧
      (∫ ξ, ‖finiteIidKacField J σ ξ (circleMap (u : ℂ) R θ)‖^2 ∂iidCoefficientMeasure ν) ≤ V := by
    have h := finite_iid_kac_field_second_moment hM hMean hSecond J hσ (circleMap (u : ℂ) R θ)
    exact ⟨h.1,h.2.trans_le (hVariance θ)⟩
  exact random_analytic_half_disk_second_moment_tail (finiteIidKacField J σ) (u : ℂ) hR hh hJoint hPath hMoment

end KacSecondMomentLimitSet
