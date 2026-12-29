import KacFiniteMomentLimitSet.GaussianComplexEuler
import KacFiniteMomentLimitSet.ComplexGaussianWeightedSeries

set_option autoImplicit false

open MeasureTheory Filter Metric KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology ENNReal

namespace KacSecondMomentLimitSet

theorem complex_power_series_analytic_of_all_radii (g : ℕ → ℝ)
    (hg : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => ‖g n‖*r^n)) :
    AnalyticOnNhd ℂ (gaussianComplexPowerSeries g) (ball 0 1) := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n => (g n : ℂ))
  have hFun : gaussianComplexPowerSeries g = p.sum := by
    funext z
    simpa only [p,gaussianComplexPowerSeries,smul_eq_mul] using
      (FormalMultilinearSeries.ofScalars_sum_eq (fun n => (g n : ℂ)) z).symm
  have hRadius : 1 ≤ p.radius := by
    apply ENNReal.le_of_forall_nnreal_lt
    intro r hr
    apply FormalMultilinearSeries.le_radius_of_summable
    have hr₁ : (r : ℝ) < 1 := by exact_mod_cast hr
    simpa only [p,FormalMultilinearSeries.ofScalars_norm,Complex.norm_real] using hg r r.coe_nonneg hr₁
  rw [hFun]
  intro z hz
  apply (p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hRadius)).analyticAt_of_mem
  have hInside : z ∈ eball (0 : ℂ) (1 : ℝ≥0∞) := by
    change edist z 0 < 1
    rw [edist_dist,ENNReal.ofReal_lt_one]
    exact hz
  exact lt_of_lt_of_le hInside hRadius

noncomputable def maskedGaussianCoefficient (A : Set ℕ) (g : ℕ → ℝ) (j : ℕ) : ℝ := by
  classical
  exact if j ∈ A then g j else 0

noncomputable def maskedGaussianKacWeight (A : Set ℕ) (z : ℂ) (j : ℕ) : ℂ := by
  classical
  exact if j ∈ A then (Complex.cosh z)⁻¹*Complex.tanh z^j else 0

noncomputable def maskedGaussianKacField (A : Set ℕ) (g : ℕ → ℝ) (z : ℂ) : ℂ :=
  complexGaussianWeightedSeries (maskedGaussianKacWeight A z) g

theorem masked_gaussian_kac_field_series (A : Set ℕ) (g : ℕ → ℝ) (z : ℂ) :
    maskedGaussianKacField A g z = (Complex.cosh z)⁻¹*
      gaussianComplexPowerSeries (maskedGaussianCoefficient A g) (Complex.tanh z) := by
  classical
  simp only [maskedGaussianKacField,complexGaussianWeightedSeries,gaussianComplexPowerSeries,←tsum_mul_left]
  apply tsum_congr
  intro j
  by_cases hj : j ∈ A <;> simp [maskedGaussianKacWeight,maskedGaussianCoefficient,hj] <;> ring

theorem masked_gaussian_all_radii {g : ℕ → ℝ}
    (hg : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => ‖g n‖*r^n)) (A : Set ℕ) :
    ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => ‖maskedGaussianCoefficient A g n‖*r^n) := by
  classical
  intro r hr hr₁
  refine (hg r hr hr₁).of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr _)) ?_
  intro n
  by_cases hn : n ∈ A
  · simp only [maskedGaussianCoefficient,if_pos hn,le_refl]
  · simp only [maskedGaussianCoefficient,if_neg hn,norm_zero,zero_mul]
    positivity

theorem masked_gaussian_kac_analytic_ae :
    ∀ᵐ g ∂gaussianCoefficientMeasure, ∀ A : Set ℕ, ∀ z : ℂ,
      0 ≤ z.re → |z.im| ≤ 1/4 → AnalyticAt ℂ (maskedGaussianKacField A g) z := by
  filter_upwards [gaussianCoefficient_allRadii_ae] with g hg
  intro A z hx hy
  have hCosh := complex_cosh_strip_ne_zero hx hy
  have hTanh : AnalyticAt ℂ Complex.tanh z :=
    Complex.analyticAt_sinh.div Complex.analyticAt_cosh hCosh
  have hInside : Complex.tanh z ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball,dist_zero_right] using complex_tanh_strip_lt_one hx hy
  have hSeries := complex_power_series_analytic_of_all_radii _ (masked_gaussian_all_radii hg A)
  have h := (Complex.analyticAt_cosh.inv hCosh).mul ((hSeries _ hInside).comp hTanh)
  have hFun : maskedGaussianKacField A g = fun w => (Complex.cosh w)⁻¹*
      gaussianComplexPowerSeries (maskedGaussianCoefficient A g) (Complex.tanh w) :=
    funext (masked_gaussian_kac_field_series A g)
  rw [hFun]
  exact h

theorem masked_gaussian_kac_terms_summable_ae :
    ∀ᵐ g ∂gaussianCoefficientMeasure, ∀ A : Set ℕ, ∀ z : ℂ,
      0 ≤ z.re → |z.im| ≤ 1/4 →
      Summable (fun j => maskedGaussianKacWeight A z j*(g j : ℂ)) := by
  classical
  filter_upwards [gaussianCoefficient_allRadii_ae] with g hg
  intro A z hx hy
  have hSum := (hg ‖Complex.tanh z‖ (norm_nonneg _) (complex_tanh_strip_lt_one hx hy)).mul_left
    ‖(Complex.cosh z)⁻¹‖
  apply Summable.of_norm
  refine hSum.of_nonneg_of_le (fun j => norm_nonneg _) ?_
  intro j
  by_cases hj : j ∈ A
  · simp only [maskedGaussianKacWeight,if_pos hj,norm_mul,norm_pow,Complex.norm_real]
    exact le_of_eq (by ring)
  · simp only [maskedGaussianKacWeight,if_neg hj,zero_mul,norm_zero]
    positivity

end KacSecondMomentLimitSet
