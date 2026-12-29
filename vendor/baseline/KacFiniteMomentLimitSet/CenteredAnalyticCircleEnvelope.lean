import KacFiniteMomentLimitSet.ComplexWeightedCenteredMoments
import KacFiniteMomentLimitSet.AnalyticCircleBound
import KacFiniteMomentLimitSet.RandomCircleMoment

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Complex Metric Set Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def centeredCoefficientCircleEnvelope {Ω ι : Type*} [Fintype ι]
    (X : ι → Ω → ℝ) (c : ι → ℂ → ℂ) (z₀ : ℂ) (R : ℝ) (ω : Ω) : ℝ :=
  2 * Real.circleAverage (fun z => ‖∑ i, (X i ω : ℂ) * c i z‖) z₀ R

theorem centeredCoefficientCircleEnvelope_nonnegative {Ω ι : Type*} [Fintype ι]
    (X : ι → Ω → ℝ) (c : ι → ℂ → ℂ) (z₀ : ℂ) (R : ℝ) (ω : Ω) :
    0 ≤ centeredCoefficientCircleEnvelope X c z₀ R ω :=
  mul_nonneg (by norm_num) (Real.circleAverage_nonneg_of_nonneg (fun _ _ => norm_nonneg _))

set_option maxHeartbeats 1200000 in
theorem centered_analytic_sum_circle_envelope
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (B V : ι → ℝ) (c : ι → ℂ → ℂ) (hB : ∀ i, 0 ≤ B i) (hV : ∀ i, 0 ≤ V i)
    (hBound : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ B i)
    (hMean : ∀ i, (∫ ω, X i ω ∂P) = 0) (hSecond : ∀ i, (∫ ω, X i ω ^ 2 ∂P) ≤ V i)
    (z₀ : ℂ) {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    (hMeas : ∀ i, Measurable (c i)) (hAnalytic : ∀ i, AnalyticOnNhd ℂ (c i) (closedBall z₀ R))
    (hRadius : ∀ z ∈ sphere z₀ R, ∀ i, ‖c i z‖ * B i ≤ L)
    (hVariance : ∀ z ∈ sphere z₀ R, (∑ i, V i * ‖c i z‖ ^ 2) ≤ L ^ 2) :
    (∀ ω z, ‖z - z₀‖ ≤ R / 2 →
      ‖∑ i, (X i ω : ℂ) * c i z‖ ≤ centeredCoefficientCircleEnvelope X c z₀ R ω) ∧
      ∀ n : ℕ, Integrable (fun ω => centeredCoefficientCircleEnvelope X c z₀ R ω ^ n) P ∧
        (∫ ω, centeredCoefficientCircleEnvelope X c z₀ R ω ^ n ∂P) ≤
          (4 * Real.exp (Real.exp 1)) * (n.factorial : ℝ) * (4 * L) ^ n := by
  let F (ω : Ω) (z : ℂ) : ℂ := ∑ i, (X i ω : ℂ) * c i z
  have hPath (ω : Ω) : AnalyticOnNhd ℂ (F ω) (closedBall z₀ R) := by
    intro z hz
    exact Finset.analyticAt_fun_sum Finset.univ (fun i _ => analyticAt_const.mul (hAnalytic i z hz))
  have hJoint : AEStronglyMeasurable (fun p : ℝ × Ω => F p.2 (circleMap z₀ R p.1)) (circleAngleMeasure.prod P) := by
    have hJointMeas : Measurable (fun p : ℝ × Ω => F p.2 (circleMap z₀ R p.1)) := by
      dsimp only [F]
      fun_prop
    exact hJointMeas.aestronglyMeasurable
  have hCont : ∀ᵐ ω ∂P, ContinuousOn (F ω) (sphere z₀ |R|) := by
    apply ae_of_all
    intro ω
    rw [abs_of_pos hR]
    exact (hPath ω).continuousOn.mono sphere_subset_closedBall
  refine ⟨?_, ?_⟩
  · intro ω z hz
    have hDiff : DiffContOnCl ℂ (F ω) (ball z₀ R) := by
      apply DifferentiableOn.diffContOnCl
      simpa only [closure_ball z₀ hR.ne'] using (hPath ω).differentiableOn
    exact analytic_half_disk_norm_le_circle_average hR hDiff hz
  · intro n
    have hPoint (θ : ℝ) : Integrable (fun ω => ‖F ω (circleMap z₀ R θ)‖ ^ n) P ∧
        (∫ ω, ‖F ω (circleMap z₀ R θ)‖ ^ n ∂P) ≤
          (4 * Real.exp (Real.exp 1)) * (n.factorial : ℝ) * (2 * L) ^ n := by
      have hz := circleMap_mem_sphere z₀ hR.le θ
      exact independent_complex_weighted_centered_power_moments X hX hInd B V
        (fun i => c i (circleMap z₀ R θ)) hB hV hBound hMean hSecond hL
        (hRadius _ hz) (hVariance _ hz) n
    have hCircle := random_circle_average_norm_power_bound F z₀ R hJoint hCont n _ hPoint
    have hInt : Integrable (fun ω => centeredCoefficientCircleEnvelope X c z₀ R ω ^ n) P := by
      simpa only [centeredCoefficientCircleEnvelope, F, mul_pow] using hCircle.1.const_mul ((2 : ℝ) ^ n)
    refine ⟨hInt, ?_⟩
    simp only [centeredCoefficientCircleEnvelope, mul_pow]
    rw [integral_const_mul]
    have hScale := mul_le_mul_of_nonneg_left hCircle.2 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)
    convert hScale using 1
    rw [show (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n by rw [← mul_pow]; norm_num,
      mul_pow]
    ring

end KacFiniteMomentLimitSet
