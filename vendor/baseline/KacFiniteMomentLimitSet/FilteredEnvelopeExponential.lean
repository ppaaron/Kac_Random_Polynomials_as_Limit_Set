import KacFiniteMomentLimitSet.ComplexGaussianExponential
import KacFiniteMomentLimitSet.RandomCircleExponential
import KacFiniteMomentLimitSet.FilteredAnalyticEnvelope

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611 Complex Metric Set

namespace KacFiniteMomentLimitSet

theorem filteredGaussianComplexProcess_uniform_absolute_exponential (k : ℕ) :
    ∃ ρ M : ℝ, 0 < ρ ∧ ρ ≤ 1 / 8 ∧ 0 < M ∧
      ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k → ∀ u : ℝ, 2 ≤ u →
      ∀ z : ℂ, ‖z - (u : ℂ)‖ ≤ ρ →
        Integrable (fun sample => Real.exp (‖filteredGaussianComplexProcess P sample z‖ / 2)) gaussianCoefficientMeasure ∧
        (∫ sample, Real.exp (‖filteredGaussianComplexProcess P sample z‖ / 2) ∂gaussianCoefficientMeasure) ≤ M := by
  obtain ⟨ρ, C, hρ, hρ₁, hC, hSecond⟩ := filteredGaussianComplexProcess_uniform_second_moment k
  refine ⟨ρ, 4 * Real.exp (C / 2), hρ, hρ₁, by positivity, ?_⟩
  intro P hP hDegree u hu z hz
  have hSmall : ‖z - (u : ℂ)‖ ≤ 1 / 4 := hz.trans (hρ₁.trans (by norm_num))
  obtain ⟨hRe, hIm, _⟩ := complex_disk_real_geometry hu hSmall
  have hWeights := filteredComplexWeight_absolute_summable P hRe hIm
  have hFormula := (complexGaussianWeightedSeries_second_moment hWeights).2
  simp_rw [← filteredGaussianComplexProcess_eq_weightedSeries] at hFormula
  have hVariance : (∑' j, ‖filteredComplexWeight P z j‖ ^ 2) ≤ C :=
    hFormula.symm.trans_le (hSecond P hP hDegree u hu z hz).2
  have h := complexGaussianWeightedSeries_absolute_exponential hWeights hVariance
  simpa only [← filteredGaussianComplexProcess_eq_weightedSeries] using h

theorem filteredGaussianComplexProcess_exponential_envelope (k : ℕ) :
    ∃ ρ M : ℝ, 0 < ρ ∧ ρ ≤ 1 / 8 ∧ 0 < M ∧
      ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k → ∀ u : ℝ, 2 ≤ u →
        (∀ᵐ sample ∂gaussianCoefficientMeasure, ∀ z : ℂ, ‖z - (u : ℂ)‖ ≤ ρ / 2 →
          ‖filteredGaussianComplexProcess P sample z‖ ≤ filteredComplexCircleEnvelope P u ρ sample) ∧
        Integrable (fun sample => Real.exp (filteredComplexCircleEnvelope P u ρ sample / 4)) gaussianCoefficientMeasure ∧
        (∫ sample, Real.exp (filteredComplexCircleEnvelope P u ρ sample / 4) ∂gaussianCoefficientMeasure) ≤ M := by
  obtain ⟨rA, hrA, hrA₁, hAnalytic⟩ := filteredGaussianComplexProcess_uniform_analytic k
  obtain ⟨rJ, hrJ, _, hJoint⟩ := filteredGaussianComplexProcess_circle_joint_measurable k
  obtain ⟨rM, M, hrM, _, hM, hMoment⟩ := filteredGaussianComplexProcess_uniform_absolute_exponential k
  let ρ : ℝ := min rA (min rJ rM)
  have hρ : 0 < ρ := lt_min hrA (lt_min hrJ hrM)
  have hρA : ρ ≤ rA := min_le_left _ _
  have hρJ : ρ ≤ rJ := (min_le_right _ _).trans (min_le_left _ _)
  have hρM : ρ ≤ rM := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ, M, hρ, hρA.trans hrA₁, hM, ?_⟩
  intro P hP hDegree u hu
  have hPath : ∀ᵐ sample ∂gaussianCoefficientMeasure,
      AnalyticOnNhd ℂ (filteredGaussianComplexProcess P sample) (closedBall (u : ℂ) ρ) := by
    filter_upwards [hAnalytic] with sample hsample
    intro z hz
    exact hsample P hP hDegree u hu z ((mem_closedBall_iff_norm.mp hz).trans hρA)
  refine ⟨?_, ?_⟩
  · filter_upwards [hPath] with sample hsample
    have hDiff : DiffContOnCl ℂ (filteredGaussianComplexProcess P sample) (ball (u : ℂ) ρ) := by
      apply DifferentiableOn.diffContOnCl
      simpa only [closure_ball (u : ℂ) hρ.ne'] using hsample.differentiableOn
    exact fun z hz => analytic_half_disk_norm_le_circle_average hρ hDiff hz
  · have hCircleCont : ∀ᵐ sample ∂gaussianCoefficientMeasure,
        ContinuousOn (filteredGaussianComplexProcess P sample) (sphere (u : ℂ) |ρ|) := by
      filter_upwards [hPath] with sample hsample
      rw [abs_of_pos hρ]
      exact hsample.continuousOn.mono sphere_subset_closedBall
    have hθ (θ : ℝ) :
        Integrable (fun sample => Real.exp (‖filteredGaussianComplexProcess P sample (circleMap (u : ℂ) ρ θ)‖ / 2)) gaussianCoefficientMeasure ∧
        (∫ sample, Real.exp (‖filteredGaussianComplexProcess P sample (circleMap (u : ℂ) ρ θ)‖ / 2) ∂gaussianCoefficientMeasure) ≤ M := by
      apply hMoment P hP hDegree u hu _ _
      have hEq := mem_sphere_iff_norm.mp (circleMap_mem_sphere (u : ℂ) hρ.le θ)
      exact hEq.le.trans hρM
    have h := random_circle_average_norm_exponential_bound (filteredGaussianComplexProcess P) (u : ℂ) ρ M
      (hJoint P hP hDegree u ρ hu hρ.le hρJ) hCircleCont hθ
    have hEq : (fun sample => Real.exp (filteredComplexCircleEnvelope P u ρ sample / 4)) =
        (fun sample => Real.exp (Real.circleAverage (fun z => ‖filteredGaussianComplexProcess P sample z‖) (u : ℂ) ρ / 2)) := by
      funext sample
      congr 1
      dsimp only [filteredComplexCircleEnvelope]
      ring
    rw [hEq]
    exact h

end KacFiniteMomentLimitSet
