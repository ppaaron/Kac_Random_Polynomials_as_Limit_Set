import KacFiniteMomentLimitSet.ComplexGaussianExponential

set_option autoImplicit false

open MeasureTheory KacLimitSet2611 KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

theorem complex_gaussian_weighted_series_scale (a : ℕ → ℂ) (c : ℂ) (g : ℕ → ℝ) :
    complexGaussianWeightedSeries (fun j => c*a j) g = c*complexGaussianWeightedSeries a g := by
  simp only [complexGaussianWeightedSeries,mul_assoc,tsum_mul_left]

theorem complex_gaussian_scaled_absolute_exponential {a : ℕ → ℂ}
    (ha : Summable (fun j => ‖a j‖)) {σ : ℝ} (hσ : 0 < σ)
    (hVariance : (∑' j, ‖a j‖^2) ≤ σ^2) :
    Integrable (fun g => Real.exp (‖complexGaussianWeightedSeries a g‖/(2*σ))) gaussianCoefficientMeasure ∧
      (∫ g, Real.exp (‖complexGaussianWeightedSeries a g‖/(2*σ)) ∂gaussianCoefficientMeasure) ≤ 4*Real.exp (1/2 : ℝ) := by
  let b (j : ℕ) : ℂ := (σ : ℂ)⁻¹*a j
  have hNorm (j : ℕ) : ‖b j‖ = σ⁻¹*‖a j‖ := by
    simp only [b,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hσ]
  have hb : Summable (fun j => ‖b j‖) := by
    simpa only [hNorm] using ha.mul_left σ⁻¹
  have hSquare : (∑' j, ‖b j‖^2) ≤ 1 := by
    simp only [hNorm,mul_pow,tsum_mul_left]
    calc
      _ ≤ σ⁻¹^2*σ^2 := mul_le_mul_of_nonneg_left hVariance (sq_nonneg _)
      _ = 1 := by field_simp [hσ.ne']
  have hMoment := complexGaussianWeightedSeries_absolute_exponential hb hSquare
  have hFun : (fun g => Real.exp (‖complexGaussianWeightedSeries a g‖/(2*σ))) =
      (fun g => Real.exp (‖complexGaussianWeightedSeries b g‖/2)) := by
    funext g
    rw [show b = fun j => (σ : ℂ)⁻¹*a j from rfl,complex_gaussian_weighted_series_scale,norm_mul,norm_inv,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hσ]
    congr 1
    ring
  rw [hFun]
  exact hMoment

end KacSecondMomentLimitSet
