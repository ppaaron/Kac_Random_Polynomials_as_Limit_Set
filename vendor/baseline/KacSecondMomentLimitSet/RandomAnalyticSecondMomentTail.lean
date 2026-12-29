import KacFiniteMomentLimitSet.RandomCircleMoment
import KacFiniteMomentLimitSet.AnalyticCircleBound
import KacFiniteMomentLimitSet.MeasurableAeException
import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Metric Complex KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

theorem random_analytic_half_disk_second_moment_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : Ω → ℂ → ℂ) (c : ℂ) {R M h : ℝ} (hR : 0 < R) (hh : 0 < h)
    (hJoint : AEStronglyMeasurable (fun p : ℝ × Ω => F p.2 (circleMap c R p.1)) (circleAngleMeasure.prod P))
    (hPath : ∀ᵐ ω ∂ P, AnalyticOnNhd ℂ (F ω) (closedBall c R))
    (hMoment : ∀ θ : ℝ, Integrable (fun ω => ‖F ω (circleMap c R θ)‖^2) P ∧
      (∫ ω, ‖F ω (circleMap c R θ)‖^2 ∂ P) ≤ M) :
    ∃ E : Set Ω, MeasurableSet E ∧ P.real E ≤ 4*M/h^2 ∧
      ∀ ω ∉ E, ∀ z : ℂ, ‖z-c‖ ≤ R/2 → ‖F ω z‖ ≤ h := by
  let W (ω : Ω) : ℝ := 2*Real.circleAverage (fun z => ‖F ω z‖) c R
  have hCont : ∀ᵐ ω ∂ P, ContinuousOn (F ω) (sphere c |R|) := by
    filter_upwards [hPath] with ω hω
    rw [abs_of_pos hR]
    exact hω.continuousOn.mono sphere_subset_closedBall
  have hMom := random_circle_average_norm_power_bound F c R hJoint hCont 2 M hMoment
  have hWInt : Integrable (fun ω => W ω^2) P := by
    simpa only [W,mul_pow,show (2 : ℝ)^2 = 4 by norm_num] using hMom.1.const_mul 4
  have hWBound : (∫ ω, W ω^2 ∂ P) ≤ 4*M := by
    simp only [W,mul_pow,show (2 : ℝ)^2 = 4 by norm_num,integral_const_mul]
    exact mul_le_mul_of_nonneg_left hMom.2 (by norm_num)
  have hDominance : ∀ᵐ ω ∂ P, ∀ z : ℂ, ‖z-c‖ ≤ R/2 → ‖F ω z‖ ≤ W ω := by
    filter_upwards [hPath] with ω hω
    have hDiff : DiffContOnCl ℂ (F ω) (ball c R) := by
      apply DifferentiableOn.diffContOnCl
      simpa only [closure_ball c hR.ne'] using hω.differentiableOn
    exact fun z hz => analytic_half_disk_norm_le_circle_average hR hDiff hz
  obtain ⟨E₀,hE₀,hNull,hGood⟩ := measurable_exception_of_ae hDominance
  let B : Set Ω := {ω | h < W ω}
  let E₁ : Set Ω := toMeasurable P B
  have hTail : P.real E₁ ≤ 4*M/h^2 := by
    have hSub : B ⊆ {ω | h^2 ≤ W ω^2} := by
      intro ω hω
      exact pow_le_pow_left₀ hh.le (show h ≤ W ω from hω.le) 2
    have hEq : P.real E₁ = P.real B := congrArg ENNReal.toReal (measure_toMeasurable (μ := P) B)
    rw [hEq]
    have hMarkov := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall (fun ω => sq_nonneg (W ω))) hWInt (h^2)
    have hMono := measureReal_mono (μ := P) hSub
    apply (le_div_iff₀ (sq_pos_of_pos hh)).mpr
    exact (mul_le_mul_of_nonneg_right hMono (sq_nonneg h)).trans (by nlinarith only [hMarkov,hWBound])
  have hNullReal : P.real E₀ = 0 := by simp only [Measure.real,hNull,ENNReal.toReal_zero]
  refine ⟨E₀ ∪ E₁,hE₀.union (measurableSet_toMeasurable P B),?_,?_⟩
  · exact (measureReal_union_le _ _).trans (by linarith only [hNullReal,hTail])
  · intro ω hω z hz
    have hNo₀ : ω ∉ E₀ := fun h => hω (Or.inl h)
    have hNo₁ : ω ∉ E₁ := fun h => hω (Or.inr h)
    have hBound : W ω ≤ h := le_of_not_gt (fun hB => hNo₁ (subset_toMeasurable P B hB))
    exact (hGood ω hNo₀ z hz).trans hBound

end KacSecondMomentLimitSet
