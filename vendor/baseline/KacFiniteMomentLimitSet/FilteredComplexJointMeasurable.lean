import KacFiniteMomentLimitSet.GaussianSeriesJointMeasurable
import KacFiniteMomentLimitSet.CircleAngleMeasure
import KacFiniteMomentLimitSet.FilteredComplexSecondMoment

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611 Complex Metric

namespace KacFiniteMomentLimitSet

theorem filteredComplexWeight_analytic (P : ℝ[X]) (n : ℕ) {z : ℂ}
    (hRe : 0 ≤ z.re) (hIm : |z.im| ≤ 1 / 4) (hVar : 0 < (filteredComplexVariance P z).re) :
    AnalyticAt ℂ (fun w => filteredComplexWeight P w n) z := by
  have hTanh : AnalyticAt ℂ Complex.tanh z :=
    Complex.analyticAt_sinh.div Complex.analyticAt_cosh (complex_cosh_strip_ne_zero hRe hIm)
  have hV := filteredComplexVariance_analytic P hRe hIm
  have hSlit : filteredComplexVariance P z ∈ Complex.slitPlane := Or.inl hVar
  have hSqrt := ((Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane) _ hSlit).comp
    (f := filteredComplexVariance P) (x := z) hV
  have hNe : Complex.sqrt (filteredComplexVariance P z) ≠ 0 := by
    intro hZero
    have hSquare := complex_sqrt_square (filteredComplexVariance P z)
    rw [hZero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hSquare
    have hVZero : filteredComplexVariance P z = 0 := hSquare.symm
    rw [hVZero, Complex.zero_re] at hVar
    exact lt_irrefl _ hVar
  exact (analyticAt_const.mul (hTanh.pow n)).div hSqrt hNe

theorem filteredGaussianComplexProcess_circle_joint_measurable (k : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 8 ∧ ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k →
      ∀ u R : ℝ, 2 ≤ u → 0 ≤ R → R ≤ ρ →
      AEStronglyMeasurable (fun p : ℝ × (ℕ → ℝ) =>
        filteredGaussianComplexProcess P p.2 (circleMap (u : ℂ) R p.1))
          (circleAngleMeasure.prod gaussianCoefficientMeasure) := by
  obtain ⟨ρ, hρ, hρ₁, hBranch⟩ := filteredComplexVariance_uniform_neighborhood k
  refine ⟨ρ, hρ, hρ₁, ?_⟩
  intro P hP hDegree u R hu hR hRρ
  let z : ℝ → ℂ := circleMap (u : ℂ) R
  have hz (θ : ℝ) : ‖z θ - (u : ℂ)‖ ≤ ρ := by
    have hEq : ‖z θ - (u : ℂ)‖ = R := mem_sphere_iff_norm.mp (circleMap_mem_sphere (u : ℂ) hR θ)
    exact hEq.le.trans hRρ
  have hGeom (θ : ℝ) : 0 ≤ (z θ).re ∧ |(z θ).im| ≤ 1 / 4 := by
    have hSmall : ‖z θ - (u : ℂ)‖ ≤ 1 / 4 := (hz θ).trans (hρ₁.trans (by norm_num))
    obtain ⟨hRe, hIm, _⟩ := complex_disk_real_geometry hu hSmall
    exact ⟨hRe, hIm⟩
  have hVar (θ : ℝ) : 0 < (filteredComplexVariance P (z θ)).re :=
    (div_pos (filteredGaussianVariance_positive hP hu) (by norm_num)).trans_le
      (hBranch P hP hDegree u hu (z θ) (hz θ)).2.1
  have hWeight (n : ℕ) : Measurable (fun θ => filteredComplexWeight P (z θ) n) := by
    have hContinuous : Continuous (fun θ => filteredComplexWeight P (z θ) n) := by
      apply continuous_iff_continuousAt.mpr
      intro θ
      exact (filteredComplexWeight_analytic P n (hGeom θ).1 (hGeom θ).2 (hVar θ)).continuousAt.comp
        (continuous_circleMap (u : ℂ) R).continuousAt
    exact hContinuous.measurable
  have hSum : ∀ᵐ sample ∂gaussianCoefficientMeasure, ∀ θ : ℝ,
      Summable (fun n => filteredComplexWeight P (z θ) n * (sample n : ℂ)) := by
    filter_upwards [polynomialGaussian_allRadii_ae] with sample hsample
    intro θ
    let r : ℝ := ‖Complex.tanh (z θ)‖
    have hr : 0 ≤ r := norm_nonneg _
    have hr₁ : r < 1 := complex_tanh_strip_lt_one (hGeom θ).1 (hGeom θ).2
    have h := (hsample P r hr hr₁).div_const ‖Complex.sqrt (filteredComplexVariance P (z θ))‖
    have hNorm : Summable (fun n => ‖filteredComplexWeight P (z θ) n * (sample n : ℂ)‖) := by
      convert h using 1
      funext n
      simp only [filteredComplexWeight, norm_mul, norm_div, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_mul]
      dsimp only [r]
      ring
    exact hNorm.of_norm
  have hJoint := complexGaussianWeightedSeries_joint_aestronglyMeasurable circleAngleMeasure
    (fun θ n => filteredComplexWeight P (z θ) n) hWeight hSum
  simpa only [filteredGaussianComplexProcess_eq_weightedSeries] using hJoint

end KacFiniteMomentLimitSet
