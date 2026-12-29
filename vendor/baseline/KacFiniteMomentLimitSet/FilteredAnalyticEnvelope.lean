import KacFiniteMomentLimitSet.FilteredComplexMoments
import KacFiniteMomentLimitSet.FilteredComplexJointMeasurable
import KacFiniteMomentLimitSet.RandomCircleMoment
import KacFiniteMomentLimitSet.AnalyticCircleBound

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611 Complex Metric Set

namespace KacFiniteMomentLimitSet

noncomputable def filteredComplexCircleEnvelope (P : ℝ[X]) (u R : ℝ) (sample : ℕ → ℝ) : ℝ :=
  2 * Real.circleAverage (fun z => ‖filteredGaussianComplexProcess P sample z‖) (u : ℂ) R

theorem filteredComplexCircleEnvelope_nonnegative (P : ℝ[X]) (u R : ℝ) (sample : ℕ → ℝ) :
    0 ≤ filteredComplexCircleEnvelope P u R sample :=
  mul_nonneg (by norm_num) (Real.circleAverage_nonneg_of_nonneg (fun _ _ => norm_nonneg _))

theorem filteredGaussianComplexProcess_uniform_envelope (k : ℕ) :
    ∃ ρ M : ℝ, 0 < ρ ∧ ρ ≤ 1 / 8 ∧ 0 < M ∧
      ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k → ∀ u : ℝ, 2 ≤ u →
        (∀ᵐ sample ∂gaussianCoefficientMeasure, ∀ z : ℂ, ‖z - (u : ℂ)‖ ≤ ρ / 2 →
          ‖filteredGaussianComplexProcess P sample z‖ ≤ filteredComplexCircleEnvelope P u ρ sample) ∧
        (∀ n : ℕ, Integrable (fun sample => filteredComplexCircleEnvelope P u ρ sample ^ n) gaussianCoefficientMeasure ∧
          (∫ sample, filteredComplexCircleEnvelope P u ρ sample ^ n ∂gaussianCoefficientMeasure) ≤
            M * (4 : ℝ) ^ n * (n.factorial : ℝ)) := by
  obtain ⟨rA, hrA, hrA₁, hAnalytic⟩ := filteredGaussianComplexProcess_uniform_analytic k
  obtain ⟨rJ, hrJ, _, hJoint⟩ := filteredGaussianComplexProcess_circle_joint_measurable k
  obtain ⟨rM, M, hrM, _, hM, hMoment⟩ := filteredGaussianComplexProcess_uniform_power_moments k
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
    intro z hz
    exact analytic_half_disk_norm_le_circle_average hρ hDiff hz
  · intro n
    have hCircleCont : ∀ᵐ sample ∂gaussianCoefficientMeasure,
        ContinuousOn (filteredGaussianComplexProcess P sample) (sphere (u : ℂ) |ρ|) := by
      filter_upwards [hPath] with sample hsample
      rw [abs_of_pos hρ]
      exact hsample.continuousOn.mono sphere_subset_closedBall
    have hθ (θ : ℝ) :
        Integrable (fun sample => ‖filteredGaussianComplexProcess P sample (circleMap (u : ℂ) ρ θ)‖ ^ n) gaussianCoefficientMeasure ∧
        (∫ sample, ‖filteredGaussianComplexProcess P sample (circleMap (u : ℂ) ρ θ)‖ ^ n ∂gaussianCoefficientMeasure) ≤
          M * (2 : ℝ) ^ n * (n.factorial : ℝ) := by
      apply hMoment P hP hDegree u hu _ _ n
      have hEq := mem_sphere_iff_norm.mp (circleMap_mem_sphere (u : ℂ) hρ.le θ)
      exact hEq.le.trans hρM
    have h := random_circle_average_norm_power_bound (filteredGaussianComplexProcess P) (u : ℂ) ρ
      (hJoint P hP hDegree u ρ hu hρ.le hρJ) hCircleCont n
      (M * (2 : ℝ) ^ n * (n.factorial : ℝ)) hθ
    have hEnv : Integrable (fun sample => filteredComplexCircleEnvelope P u ρ sample ^ n) gaussianCoefficientMeasure := by
      simpa only [filteredComplexCircleEnvelope, mul_pow] using h.1.const_mul ((2 : ℝ) ^ n)
    refine ⟨hEnv, ?_⟩
    simp only [filteredComplexCircleEnvelope, mul_pow]
    rw [integral_const_mul]
    have hScale := mul_le_mul_of_nonneg_left h.2 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)
    convert hScale using 1
    rw [show (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n by rw [← mul_pow]; norm_num]
    ring

end KacFiniteMomentLimitSet
