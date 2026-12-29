import KacFiniteMomentLimitSet.BilateralComplexTail

set_option autoImplicit false

open MeasureTheory KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem complexGaussianDegreeRaw_ofReal (n : ℕ) (G : ℤ → ℝ) (σ t : ℝ) :
    complexGaussianDegreeRaw n G σ (t : ℂ) =
      ((Real.cosh t)⁻¹ * gaussianPowerSeries (gaussianBackwardCoefficients n G) (σ * Real.tanh t) : ℝ) := by
  unfold complexGaussianDegreeRaw
  rw [← Complex.ofReal_cosh, ← Complex.ofReal_tanh, ← Complex.ofReal_mul,
    gaussianComplexPowerSeries_ofReal]
  simp only [Complex.ofReal_mul, Complex.ofReal_inv]

theorem complexGaussianDegreeRaw_real_agreement_ae :
    ∀ᵐ G ∂gaussianBilateralMeasure, ∀ n : ℕ, ∀ σ : ℝ, |σ| = 1 → ∀ t : ℝ,
      complexGaussianDegreeRaw n G σ (t : ℂ) = (gaussianDegreeProcess n (σ * t) G : ℂ) := by
  filter_upwards [gaussianDegreeProcess_eq_series_ae] with G hG
  intro n σ hσ t
  rw [complexGaussianDegreeRaw_ofReal, hG]
  by_cases hσ₀ : 0 ≤ σ
  · have hOne : σ = 1 := by rwa [abs_of_nonneg hσ₀] at hσ
    simp only [hOne, one_mul]
  · have hNeg : σ = -1 := by rw [abs_of_neg (lt_of_not_ge hσ₀)] at hσ; linarith only [hσ]
    simp only [hNeg, neg_one_mul, Real.cosh_neg, Real.tanh_neg]

theorem complexGaussianDegreeRaw_analytic_ae :
    ∀ᵐ G ∂gaussianBilateralMeasure, ∀ n : ℕ, ∀ σ : ℝ, |σ| = 1 →
      ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 / 4 → AnalyticAt ℂ (complexGaussianDegreeRaw n G σ) z := by
  have hSeries (n : ℕ) : ∀ᵐ G ∂gaussianBilateralMeasure,
      AnalyticOnNhd ℂ (gaussianComplexPowerSeries (gaussianBackwardCoefficients n G)) (Metric.ball 0 1) := by
    have hMP : MeasurePreserving (gaussianBackwardCoefficients n) gaussianBilateralMeasure gaussianCoefficientMeasure :=
      ⟨measurable_gaussianBackwardCoefficients n, gaussianBackwardCoefficients_map n⟩
    exact hMP.quasiMeasurePreserving.ae gaussianComplexPowerSeries_analytic_ae
  filter_upwards [ae_all_iff.mpr hSeries] with G hG
  intro n σ hσ z hx hy
  have hC := complex_cosh_strip_ne_zero hx hy
  have hT : AnalyticAt ℂ Complex.tanh z := Complex.analyticAt_sinh.div Complex.analyticAt_cosh hC
  have hInside : (σ : ℂ) * Complex.tanh z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, hσ, one_mul]
    exact complex_tanh_strip_lt_one hx hy
  have hS : AnalyticAt ℂ (fun w => (σ : ℂ) * Complex.tanh w) z := analyticAt_const.mul hT
  exact (Complex.analyticAt_cosh.inv hC).mul
    ((hG n _ hInside).comp (f := fun w : ℂ => (σ : ℂ) * Complex.tanh w) (x := z) hS)

end KacFiniteMomentLimitSet
