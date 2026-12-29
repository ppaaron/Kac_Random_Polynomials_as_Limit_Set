import KacFiniteMomentLimitSet.CenteredAnalyticCircleEnvelope
import KacFiniteMomentLimitSet.ScaledCircleExponential

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Complex Metric Set Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem centered_coefficient_circle_exponential
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (B V : ι → ℝ) (c : ι → ℂ → ℂ) (hB : ∀ i, 0 ≤ B i) (hV : ∀ i, 0 ≤ V i)
    (hBound : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ B i)
    (hMean : ∀ i, (∫ ω, X i ω ∂P) = 0) (hSecond : ∀ i, (∫ ω, X i ω ^ 2 ∂P) ≤ V i)
    (z₀ : ℂ) {R L : ℝ} (hL : 0 < L)
    (hMeas : ∀ i, Measurable (c i)) (hCont : ∀ i, ContinuousOn (c i) (sphere z₀ |R|))
    (hRadius : ∀ z ∈ sphere z₀ |R|, ∀ i, ‖c i z‖ * B i ≤ L)
    (hVariance : ∀ z ∈ sphere z₀ |R|, (∑ i, V i * ‖c i z‖ ^ 2) ≤ L ^ 2) :
    Integrable (fun ω => Real.exp (centeredCoefficientCircleEnvelope X c z₀ R ω / (4 * L))) P ∧
      (∫ ω, Real.exp (centeredCoefficientCircleEnvelope X c z₀ R ω / (4 * L)) ∂P) ≤
        4 * Real.exp (Real.exp 1) := by
  let F (ω : Ω) (z : ℂ) : ℂ := ∑ i, (X i ω : ℂ) * c i z
  have hJoint : AEStronglyMeasurable (fun p : ℝ × Ω => F p.2 (circleMap z₀ R p.1)) (circleAngleMeasure.prod P) := by
    have hJointMeas : Measurable (fun p : ℝ × Ω => F p.2 (circleMap z₀ R p.1)) := by
      dsimp only [F]
      fun_prop
    exact hJointMeas.aestronglyMeasurable
  have hPathCont : ∀ᵐ ω ∂P, ContinuousOn (F ω) (sphere z₀ |R|) := by
    apply ae_of_all
    intro ω
    exact continuousOn_finset_sum _ (fun i _ => continuousOn_const.mul (hCont i))
  have hPoint (θ : ℝ) : Integrable (fun ω => Real.exp (‖F ω (circleMap z₀ R θ)‖ / (2 * L))) P ∧
      (∫ ω, Real.exp (‖F ω (circleMap z₀ R θ)‖ / (2 * L)) ∂P) ≤ 4 * Real.exp (Real.exp 1) := by
    have hz : circleMap z₀ R θ ∈ sphere z₀ |R| := circleMap_mem_sphere' z₀ R θ
    exact independent_complex_weighted_centered_exponential X hX hInd B V
      (fun i => c i (circleMap z₀ R θ)) hB hV hBound hMean hSecond hL
      (hRadius _ hz) (hVariance _ hz)
  exact random_circle_scaled_exponential_bound F z₀ R (4 * Real.exp (Real.exp 1)) hL hJoint hPathCont hPoint

end KacFiniteMomentLimitSet
