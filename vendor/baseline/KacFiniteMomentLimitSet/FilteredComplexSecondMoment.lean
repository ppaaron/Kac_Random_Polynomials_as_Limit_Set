import KacFiniteMomentLimitSet.FilteredUniformBranch
import KacFiniteMomentLimitSet.ComplexGaussianWeightedSeries

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611

namespace KacFiniteMomentLimitSet

noncomputable def filteredComplexWeight (P : ℝ[X]) (z : ℂ) (n : ℕ) : ℂ :=
  ((P.eval (n : ℝ) : ℝ) : ℂ) * Complex.tanh z ^ n / Complex.sqrt (filteredComplexVariance P z)

theorem filteredGaussianComplexProcess_eq_weightedSeries (P : ℝ[X]) (z : ℂ) (ω : ℕ → ℝ) :
    filteredGaussianComplexProcess P ω z = complexGaussianWeightedSeries (filteredComplexWeight P z) ω := by
  unfold filteredGaussianComplexProcess filteredGaussianRaw filteredComplexPowerSeries gaussianComplexPowerSeries
    complexGaussianWeightedSeries filteredComplexWeight
  rw [← tsum_div_const]
  apply tsum_congr
  intro n
  push_cast
  ring

theorem filteredComplexWeight_absolute_summable (P : ℝ[X]) {z : ℂ} (hz : 0 ≤ z.re) (hzi : |z.im| ≤ 1 / 4) :
    Summable (fun n => ‖filteredComplexWeight P z n‖) := by
  have h := summable_abs_polynomial_geometric_div P
    (by rw [abs_of_nonneg (norm_nonneg (Complex.tanh z))]; exact complex_tanh_strip_lt_one hz hzi)
    ‖Complex.sqrt (filteredComplexVariance P z)‖
  convert h using 1
  funext n
  simp only [filteredComplexWeight, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
    abs_div, abs_mul, abs_pow, abs_of_nonneg (norm_nonneg (Complex.tanh z)),
    abs_of_nonneg (norm_nonneg (Complex.sqrt (filteredComplexVariance P z)))]

theorem filteredComplexWeight_norm_square (P : ℝ[X]) (z : ℂ) (n : ℕ) :
    ‖filteredComplexWeight P z n‖ ^ 2 =
      P.eval (n : ℝ) ^ 2 * (‖Complex.tanh z‖ ^ 2) ^ n / ‖filteredComplexVariance P z‖ := by
  rw [filteredComplexWeight, norm_div, div_pow, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, norm_pow, complex_sqrt_norm_square]
  congr 2
  rw [← pow_mul, ← pow_mul, Nat.mul_comm n 2]

theorem filteredGaussianComplexProcess_second_moment (P : ℝ[X]) {z : ℂ} (hz : 0 ≤ z.re) (hzi : |z.im| ≤ 1 / 4) :
    Integrable (fun ω => ‖filteredGaussianComplexProcess P ω z‖ ^ 2) gaussianCoefficientMeasure ∧
      (∫ ω, ‖filteredGaussianComplexProcess P ω z‖ ^ 2 ∂gaussianCoefficientMeasure) =
        polynomialGeometricSquare P (‖Complex.tanh z‖ ^ 2) / ‖filteredComplexVariance P z‖ := by
  have h := complexGaussianWeightedSeries_second_moment (filteredComplexWeight_absolute_summable P hz hzi)
  simp_rw [← filteredGaussianComplexProcess_eq_weightedSeries] at h
  refine ⟨h.1, ?_⟩
  rw [h.2]
  simp_rw [filteredComplexWeight_norm_square]
  exact tsum_div_const

theorem filteredComplexAbsoluteVariance_uniform_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k → ∀ u : ℝ, 2 ≤ u →
      ∀ z : ℂ, ‖z - (u : ℂ)‖ ≤ 1 / 4 →
      polynomialGeometricSquare P (‖Complex.tanh z‖ ^ 2) ≤ C * filteredGaussianVariance P u := by
  obtain ⟨B, hB, hRatio⟩ := polynomial_geometric_scale_ratio_dilation k filteredComplexScaleDilation_ge_one
  obtain ⟨c, C, hc, hC, hNorm⟩ := polynomial_geometric_scale_norm k
  have hA : 0 < filteredComplexScaleDilation := zero_lt_one.trans_le filteredComplexScaleDilation_ge_one
  refine ⟨B * filteredComplexScaleDilation, mul_pos hB hA, ?_⟩
  intro P hP hDegree u hu z hz
  let M := Real.cosh u ^ 2
  let m := filteredComplexScaleDilation * M
  have hM : 2 ≤ M := (gaussianTimeScale_bounds hu).1
  have hM₀ : 0 < M := by linarith only [hM]
  have hm : 2 ≤ m := hM.trans (le_mul_of_one_le_left hM₀.le filteredComplexScaleDilation_ge_one)
  have hNative : polynomialGeometricSquare P (1 - M⁻¹) = filteredGaussianVariance P u := by
    rw [← (gaussianTimeScale_bounds hu).2]
    rfl
  have h := hRatio m M hm hM le_rfl P hP hDegree
  rw [hNative] at h
  have hCancel : B * m / M = B * filteredComplexScaleDilation := by dsimp only [m]; field_simp
  rw [hCancel] at h
  have hUpper := (div_le_iff₀ (filteredGaussianVariance_positive hP hu)).mp h
  have hw : ‖Complex.tanh z‖ ^ 2 ≤ 1 - m⁻¹ := complex_disk_tanh_square_bound hu hz
  have hSum := (hNorm m hm P hDegree).1
  have hPoint (n : ℕ) : P.eval (n : ℝ) ^ 2 * (‖Complex.tanh z‖ ^ 2) ^ n ≤ P.eval (n : ℝ) ^ 2 * (1 - m⁻¹) ^ n :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hw _) (sq_nonneg _)
  have hActual := hSum.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (pow_nonneg (sq_nonneg _) _)) hPoint
  exact (hActual.tsum_le_tsum hPoint hSum).trans hUpper

theorem filteredGaussianComplexProcess_uniform_second_moment (k : ℕ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ 1 / 8 ∧ 0 < C ∧
      ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k → ∀ u : ℝ, 2 ≤ u → ∀ z : ℂ, ‖z - (u : ℂ)‖ ≤ ρ →
        Integrable (fun ω => ‖filteredGaussianComplexProcess P ω z‖ ^ 2) gaussianCoefficientMeasure ∧
        (∫ ω, ‖filteredGaussianComplexProcess P ω z‖ ^ 2 ∂gaussianCoefficientMeasure) ≤ C := by
  obtain ⟨ρ, hρ, hρ₁, hBranch⟩ := filteredComplexVariance_uniform_neighborhood k
  obtain ⟨C, hC, hAbsolute⟩ := filteredComplexAbsoluteVariance_uniform_bound k
  refine ⟨ρ, 2 * C, hρ, hρ₁, mul_pos (by norm_num) hC, ?_⟩
  intro P hP hDegree u hu z hz
  have hSmall : ‖z - (u : ℂ)‖ ≤ 1 / 4 := hz.trans (hρ₁.trans (by norm_num))
  obtain ⟨hRe, hIm, _⟩ := complex_disk_real_geometry hu hSmall
  obtain ⟨hIntegrable, hFormula⟩ := filteredGaussianComplexProcess_second_moment P hRe hIm
  refine ⟨hIntegrable, ?_⟩
  rw [hFormula]
  have hV := filteredGaussianVariance_positive hP hu
  have hLower := (hBranch P hP hDegree u hu z hz).2.2
  apply (div_le_iff₀ ((div_pos hV (by norm_num)).trans_le hLower)).mpr
  have hUpper := hAbsolute P hP hDegree u hu z hSmall
  have hMul := mul_le_mul_of_nonneg_left hLower (mul_pos (by norm_num : (0 : ℝ) < 2) hC).le
  nlinarith only [hUpper, hMul]

end KacFiniteMomentLimitSet
