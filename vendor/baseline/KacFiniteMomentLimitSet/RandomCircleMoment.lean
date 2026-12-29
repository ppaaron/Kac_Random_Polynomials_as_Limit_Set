import KacFiniteMomentLimitSet.CircleJensenPower

set_option autoImplicit false

open MeasureTheory Complex Metric Set

namespace KacFiniteMomentLimitSet

theorem random_circle_average_norm_power_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (F : Ω → ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hJoint : AEStronglyMeasurable (fun p : ℝ × Ω => F p.2 (circleMap c R p.1))
      (circleAngleMeasure.prod μ))
    (hCont : ∀ᵐ sample ∂μ, ContinuousOn (F sample) (sphere c |R|)) (n : ℕ) (M : ℝ)
    (hMom : ∀ θ : ℝ, Integrable (fun sample => ‖F sample (circleMap c R θ)‖ ^ n) μ ∧
      (∫ sample, ‖F sample (circleMap c R θ)‖ ^ n ∂μ) ≤ M) :
    Integrable (fun sample => Real.circleAverage (fun z => ‖F sample z‖) c R ^ n) μ ∧
      (∫ sample, Real.circleAverage (fun z => ‖F sample z‖) c R ^ n ∂μ) ≤ M := by
  let g (p : ℝ × Ω) : ℝ := ‖F p.2 (circleMap c R p.1)‖ ^ n
  have hg : AEStronglyMeasurable g (circleAngleMeasure.prod μ) :=
    (hJoint.norm.aemeasurable.pow_const n).aestronglyMeasurable
  have hg₀ (p : ℝ × Ω) : 0 ≤ g p := pow_nonneg (norm_nonneg _) n
  have hgNorm (p : ℝ × Ω) : ‖g p‖ = g p := Real.norm_of_nonneg (hg₀ p)
  have hInnerMeas : AEStronglyMeasurable (fun θ : ℝ => ∫ sample, g (θ, sample) ∂μ) circleAngleMeasure :=
    hg.integral_prod_right'
  have hInnerInt : Integrable (fun θ : ℝ => ∫ sample, g (θ, sample) ∂μ) circleAngleMeasure := by
    apply (integrable_const M).mono' hInnerMeas
    exact ae_of_all _ (fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun sample => hg₀ (θ, sample)))]
      exact (hMom θ).2)
  have hProd : Integrable g (circleAngleMeasure.prod μ) := by
    apply (integrable_prod_iff hg).mpr
    refine ⟨ae_of_all _ (fun θ => (hMom θ).1), ?_⟩
    simpa only [hgNorm] using hInnerInt
  let A (sample : Ω) : ℝ := ∫ θ : ℝ, ‖F sample (circleMap c R θ)‖ ∂circleAngleMeasure
  have hA : AEStronglyMeasurable A μ := hJoint.norm.prod_swap.integral_prod_right'
  have hA₀ (sample : Ω) : 0 ≤ A sample := integral_nonneg (fun _ => norm_nonneg _)
  have hBInt : Integrable (fun sample => ∫ θ : ℝ, g (θ, sample) ∂circleAngleMeasure) μ :=
    hProd.integral_prod_right
  have hJensen : ∀ᵐ sample ∂μ, A sample ^ n ≤ ∫ θ : ℝ, g (θ, sample) ∂circleAngleMeasure := by
    filter_upwards [hCont] with sample hsample
    have h := circle_average_power_jensen hsample.norm (fun _ _ => norm_nonneg _) n
    simpa only [circle_average_eq_angle_integral] using h
  have hAPower : Integrable (fun sample => A sample ^ n) μ := by
    apply hBInt.mono' (hA.aemeasurable.pow_const n).aestronglyMeasurable
    filter_upwards [hJensen] with sample hsample
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hA₀ sample) n)]
    exact hsample
  have hIntegral := integral_mono_ae hAPower hBInt hJensen
  have hSwap : (∫ sample, ∫ θ : ℝ, g (θ, sample) ∂circleAngleMeasure ∂μ) =
      ∫ θ : ℝ, ∫ sample, g (θ, sample) ∂μ ∂circleAngleMeasure := (integral_integral_swap hProd).symm
  rw [hSwap] at hIntegral
  have hLast := integral_mono hInnerInt (integrable_const M) (fun θ => (hMom θ).2)
  have hBound : (∫ sample, A sample ^ n ∂μ) ≤ M := hIntegral.trans (by simpa using hLast)
  simpa only [circle_average_eq_angle_integral] using (And.intro hAPower hBound)

end KacFiniteMomentLimitSet
