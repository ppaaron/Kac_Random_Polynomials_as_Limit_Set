import KacFiniteMomentLimitSet.RandomCircleExponential
import KacFiniteMomentLimitSet.MeasurableAeException
import Mathlib.Probability.Moments.Basic

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Metric Complex KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

theorem random_analytic_half_disk_norm_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : Ω → ℂ → ℂ) (c : ℂ) {R M : ℝ} (hR : 0 < R)
    (hJoint : AEStronglyMeasurable (fun p : ℝ × Ω => F p.2 (circleMap c R p.1)) (circleAngleMeasure.prod P))
    (hPath : ∀ᵐ ω ∂ P, AnalyticOnNhd ℂ (F ω) (closedBall c R))
    (hMoment : ∀ θ : ℝ, Integrable (fun ω => Real.exp (‖F ω (circleMap c R θ)‖/2)) P ∧
      (∫ ω, Real.exp (‖F ω (circleMap c R θ)‖/2) ∂ P) ≤ M) (h : ℝ) :
    ∃ E : Set Ω, MeasurableSet E ∧ P.real E ≤ M*Real.exp (-h/4) ∧
      ∀ ω ∉ E, ∀ z : ℂ, ‖z-c‖ ≤ R/2 → ‖F ω z‖ ≤ h := by
  let W (ω : Ω) : ℝ := 2*Real.circleAverage (fun z => ‖F ω z‖) c R
  have hCont : ∀ᵐ ω ∂ P, ContinuousOn (F ω) (sphere c |R|) := by
    filter_upwards [hPath] with ω hω
    rw [abs_of_pos hR]
    exact hω.continuousOn.mono sphere_subset_closedBall
  have hMom := random_circle_average_norm_exponential_bound F c R M hJoint hCont hMoment
  have hExp : Integrable (fun ω => Real.exp ((1/4 : ℝ)*W ω)) P := by
    convert hMom.1 using 1
    funext ω
    congr 1
    dsimp only [W]
    ring
  have hMGF : mgf W P (1/4) ≤ M := by
    change (∫ ω, Real.exp ((1/4 : ℝ)*W ω) ∂ P) ≤ M
    convert hMom.2 using 1
    congr 1
    funext ω
    congr 1
    dsimp only [W]
    ring
  have hDominance : ∀ᵐ ω ∂ P, ∀ z : ℂ, ‖z-c‖ ≤ R/2 → ‖F ω z‖ ≤ W ω := by
    filter_upwards [hPath] with ω hω
    have hDiff : DiffContOnCl ℂ (F ω) (ball c R) := by
      apply DifferentiableOn.diffContOnCl
      simpa only [closure_ball c hR.ne'] using hω.differentiableOn
    exact fun z hz => analytic_half_disk_norm_le_circle_average hR hDiff hz
  obtain ⟨E₀,hE₀,hNull,hGood⟩ := measurable_exception_of_ae hDominance
  let B : Set Ω := {ω | h < W ω}
  let E₁ := toMeasurable P B
  have hE₁ : MeasurableSet E₁ := measurableSet_toMeasurable P B
  have hTail : P.real E₁ ≤ M*Real.exp (-h/4) := by
    have hSub : B ⊆ {ω | h ≤ W ω} := fun ω hω => (show h < W ω from hω).le
    have hMarkov := measure_ge_le_exp_mul_mgf (X := W) h (by norm_num : (0 : ℝ) ≤ 1/4) hExp
    have hRealEq : P.real E₁ = P.real B := by
      exact congrArg ENNReal.toReal (measure_toMeasurable (μ := P) B)
    rw [hRealEq]
    exact ((measureReal_mono hSub).trans hMarkov).trans
      ((mul_le_mul_of_nonneg_left hMGF (Real.exp_pos _).le).trans_eq (by rw [mul_comm]; congr 1; congr 1; ring))
  have hNullReal : P.real E₀ = 0 := by simp only [Measure.real,hNull,ENNReal.toReal_zero]
  refine ⟨E₀ ∪ E₁,hE₀.union hE₁,?_,?_⟩
  · exact (measureReal_union_le _ _).trans ((add_le_add hNullReal.le hTail).trans_eq (zero_add _))
  · intro ω hω z hz
    have hNo₀ : ω ∉ E₀ := fun h => hω (Or.inl h)
    have hNo₁ : ω ∉ E₁ := fun h => hω (Or.inr h)
    have hBound : W ω ≤ h := le_of_not_gt (fun hB => hNo₁ (subset_toMeasurable P B hB))
    exact (hGood ω hNo₀ z hz).trans hBound

end KacSecondMomentLimitSet
