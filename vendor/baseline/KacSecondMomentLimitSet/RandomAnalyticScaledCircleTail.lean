import KacSecondMomentLimitSet.RandomAnalyticCircleTail

set_option autoImplicit false

open MeasureTheory Metric Complex KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

theorem random_analytic_scaled_half_disk_norm_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : Ω → ℂ → ℂ) (c : ℂ) {R M σ : ℝ} (hR : 0 < R) (hσ : 0 < σ)
    (hJoint : AEStronglyMeasurable (fun p : ℝ × Ω => F p.2 (circleMap c R p.1)) (circleAngleMeasure.prod P))
    (hPath : ∀ᵐ ω ∂ P, AnalyticOnNhd ℂ (F ω) (closedBall c R))
    (hMoment : ∀ θ : ℝ, Integrable (fun ω => Real.exp (‖F ω (circleMap c R θ)‖/(2*σ))) P ∧
      (∫ ω, Real.exp (‖F ω (circleMap c R θ)‖/(2*σ)) ∂ P) ≤ M) (h : ℝ) :
    ∃ E : Set Ω, MeasurableSet E ∧ P.real E ≤ M*Real.exp (-h/(4*σ)) ∧
      ∀ ω ∉ E, ∀ z : ℂ, ‖z-c‖ ≤ R/2 → ‖F ω z‖ ≤ h := by
  let G (ω : Ω) (z : ℂ) : ℂ := (σ : ℂ)⁻¹*F ω z
  have hNorm (ω : Ω) (z : ℂ) : ‖G ω z‖ = ‖F ω z‖/σ := by
    simp only [G,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hσ]
    ring
  have hJointG : AEStronglyMeasurable (fun p : ℝ × Ω => G p.2 (circleMap c R p.1))
      (circleAngleMeasure.prod P) := hJoint.const_mul _
  have hPathG : ∀ᵐ ω ∂ P, AnalyticOnNhd ℂ (G ω) (closedBall c R) := by
    filter_upwards [hPath] with ω hω
    exact fun z hz => analyticAt_const.mul (hω z hz)
  have hMomentG : ∀ θ : ℝ, Integrable (fun ω => Real.exp (‖G ω (circleMap c R θ)‖/2)) P ∧
      (∫ ω, Real.exp (‖G ω (circleMap c R θ)‖/2) ∂ P) ≤ M := by
    intro θ
    simpa only [hNorm,div_div,show σ*2 = 2*σ by ring] using hMoment θ
  obtain ⟨E,hE,hBound,hGood⟩ := random_analytic_half_disk_norm_tail G c hR hJointG hPathG hMomentG (h/σ)
  refine ⟨E,hE,?_,?_⟩
  · simpa only [neg_div,div_div,show σ*4 = 4*σ by ring] using hBound
  · intro ω hω z hz
    have h := hGood ω hω z hz
    rw [hNorm] at h
    exact (div_le_div_iff_of_pos_right hσ).mp h

end KacSecondMomentLimitSet
