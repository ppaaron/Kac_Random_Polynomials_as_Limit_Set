import KacFiniteMomentLimitSet.RandomCircleExponential

set_option autoImplicit false

open MeasureTheory Complex Metric Set

namespace KacFiniteMomentLimitSet

theorem random_circle_scaled_exponential_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F : Ω → ℂ → ℂ) (z₀ : ℂ) (R M : ℝ) {L : ℝ} (hL : 0 < L)
    (hJoint : AEStronglyMeasurable (fun p : ℝ × Ω => F p.2 (circleMap z₀ R p.1)) (circleAngleMeasure.prod μ))
    (hCont : ∀ᵐ ω ∂μ, ContinuousOn (F ω) (sphere z₀ |R|))
    (hPoint : ∀ θ : ℝ, Integrable (fun ω => Real.exp (‖F ω (circleMap z₀ R θ)‖ / (2 * L))) μ ∧
      (∫ ω, Real.exp (‖F ω (circleMap z₀ R θ)‖ / (2 * L)) ∂μ) ≤ M) :
    Integrable (fun ω => Real.exp ((2 * Real.circleAverage (fun z => ‖F ω z‖) z₀ R) / (4 * L))) μ ∧
      (∫ ω, Real.exp ((2 * Real.circleAverage (fun z => ‖F ω z‖) z₀ R) / (4 * L)) ∂μ) ≤ M := by
  let G (ω : Ω) (z : ℂ) := (L : ℂ)⁻¹ * F ω z
  have hNorm (ω : Ω) (z : ℂ) : ‖G ω z‖ = ‖F ω z‖ / L := by
    dsimp only [G]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    ring
  have hGJoint : AEStronglyMeasurable (fun p : ℝ × Ω => G p.2 (circleMap z₀ R p.1)) (circleAngleMeasure.prod μ) :=
    hJoint.const_mul _
  have hGCont : ∀ᵐ ω ∂μ, ContinuousOn (G ω) (sphere z₀ |R|) := hCont.mono (fun _ h => h.const_mul _)
  have hGPoint (θ : ℝ) : Integrable (fun ω => Real.exp (‖G ω (circleMap z₀ R θ)‖ / 2)) μ ∧
      (∫ ω, Real.exp (‖G ω (circleMap z₀ R θ)‖ / 2) ∂μ) ≤ M := by
    simpa only [hNorm, div_div, mul_comm L 2] using hPoint θ
  have h := random_circle_average_norm_exponential_bound G z₀ R M hGJoint hGCont hGPoint
  have hAverage (ω : Ω) : Real.circleAverage (fun z => ‖G ω z‖) z₀ R =
      Real.circleAverage (fun z => ‖F ω z‖) z₀ R / L := by
    simp only [hNorm]
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using Real.circleAverage_fun_smul
      (a := L⁻¹) (f := fun z => ‖F ω z‖) (c := z₀) (R := R)
  have hEq (ω : Ω) : Real.circleAverage (fun z => ‖G ω z‖) z₀ R / 2 =
      (2 * Real.circleAverage (fun z => ‖F ω z‖) z₀ R) / (4 * L) := by
    rw [hAverage]
    ring
  simpa only [hEq] using h

end KacFiniteMomentLimitSet
