import Mathlib

set_option autoImplicit false

open MeasureTheory Set

namespace KacSecondMomentLimitSet

theorem random_probability_integral_exponential_bound
    {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    {ν : Measure Θ} {μ : Measure Ω} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (f : Θ × Ω → ℝ) (hJoint : AEStronglyMeasurable f (ν.prod μ))
    (hPath : ∀ᵐ sample ∂μ, Integrable (fun t => f (t, sample)) ν ∧
      Integrable (fun t => Real.exp (f (t, sample))) ν)
    (M : ℝ) (hPoint : ∀ᵐ t ∂ν, Integrable (fun sample => Real.exp (f (t, sample))) μ ∧
      (∫ sample, Real.exp (f (t, sample)) ∂μ) ≤ M) :
    Integrable (fun sample => Real.exp (∫ t, f (t, sample) ∂ν)) μ ∧
      (∫ sample, Real.exp (∫ t, f (t, sample) ∂ν) ∂μ) ≤ M := by
  let g (p : Θ × Ω) := Real.exp (f p)
  have hg : AEStronglyMeasurable g (ν.prod μ) := Real.continuous_exp.comp_aestronglyMeasurable hJoint
  have hgNorm (p : Θ × Ω) : ‖g p‖ = g p := Real.norm_of_nonneg (Real.exp_pos _).le
  have hInnerMeas : AEStronglyMeasurable (fun t => ∫ sample, g (t, sample) ∂μ) ν := hg.integral_prod_right'
  have hInnerInt : Integrable (fun t => ∫ sample, g (t, sample) ∂μ) ν := by
    apply (integrable_const M).mono' hInnerMeas
    filter_upwards [hPoint] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun sample => (Real.exp_pos _).le))]
    exact ht.2
  have hProd : Integrable g (ν.prod μ) := by
    apply (integrable_prod_iff hg).mpr
    refine ⟨hPoint.mono (fun _ h => h.1), ?_⟩
    simpa only [hgNorm] using hInnerInt
  have hRight : Integrable (fun sample => ∫ t, g (t, sample) ∂ν) μ := hProd.integral_prod_right
  have hJensen : ∀ᵐ sample ∂μ, Real.exp (∫ t, f (t, sample) ∂ν) ≤ ∫ t, g (t, sample) ∂ν := by
    filter_upwards [hPath] with sample hsample
    exact (convexOn_exp : ConvexOn ℝ univ Real.exp).map_integral_le Real.continuous_exp.continuousOn
      isClosed_univ (ae_of_all _ (fun _ => mem_univ _)) hsample.1 hsample.2
  have hMeas : AEStronglyMeasurable (fun sample => Real.exp (∫ t, f (t, sample) ∂ν)) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable hJoint.prod_swap.integral_prod_right'
  have hInt : Integrable (fun sample => Real.exp (∫ t, f (t, sample) ∂ν)) μ :=
    hRight.mono' hMeas (hJensen.mono (fun _ h => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact h))
  refine ⟨hInt, (integral_mono_ae hInt hRight hJensen).trans ?_⟩
  rw [← integral_integral_swap hProd]
  exact (integral_mono_ae hInnerInt (integrable_const M) (hPoint.mono (fun _ h => h.2))).trans_eq (by simp)

end KacSecondMomentLimitSet
