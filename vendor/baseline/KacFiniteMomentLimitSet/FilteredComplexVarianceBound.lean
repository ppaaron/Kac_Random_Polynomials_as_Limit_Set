import KacFiniteMomentLimitSet.FilteredGaussianHolomorphic
import KacFiniteMomentLimitSet.FilteredComplexScaleGeometry
import KacFiniteMomentLimitSet.PolynomialScaleComparison
import Mathlib.Analysis.Complex.Schwarz

set_option autoImplicit false

open Polynomial MeasureTheory KacLimitSet2611 Set Metric

namespace KacFiniteMomentLimitSet

theorem complexPolynomialSquareSeries_norm_le (P : ℝ[X]) {w : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hw : ‖w‖ ≤ r) (hSum : Summable (fun n : ℕ => P.eval (n : ℝ) ^ 2 * r ^ n)) :
    ‖gaussianComplexPowerSeries (fun n => P.eval (n : ℝ) ^ 2) w‖ ≤ polynomialGeometricSquare P r := by
  have hTerm (n : ℕ) : ‖((P.eval (n : ℝ) ^ 2 : ℝ) : ℂ) * w ^ n‖ ≤ P.eval (n : ℝ) ^ 2 * r ^ n := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw _) (sq_nonneg _)
  have hNormSum := hSum.of_nonneg_of_le (fun _ => norm_nonneg _) hTerm
  exact (norm_tsum_le_tsum_norm hNormSum).trans (hNormSum.tsum_le_tsum hTerm hSum)

theorem filteredComplexVariance_uniform_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k → ∀ u : ℝ, 2 ≤ u →
      ∀ z : ℂ, ‖z - (u : ℂ)‖ ≤ 1 / 4 → ‖filteredComplexVariance P z‖ ≤ C * filteredGaussianVariance P u := by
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
  have hw : ‖Complex.tanh z ^ 2‖ ≤ 1 - m⁻¹ := by
    rw [norm_pow]
    exact complex_disk_tanh_square_bound hu hz
  have hr : 0 ≤ 1 - m⁻¹ := (norm_nonneg _).trans hw
  exact (complexPolynomialSquareSeries_norm_le P hr hw (hNorm m hm P hDegree).1).trans hUpper

theorem filteredComplexVariance_uniform_variation (k : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k → ∀ u : ℝ, 2 ≤ u →
      ∀ z : ℂ, ‖z - (u : ℂ)‖ < 1 / 4 →
      ‖filteredComplexVariance P z - (filteredGaussianVariance P u : ℂ)‖ ≤
        L * filteredGaussianVariance P u * ‖z - (u : ℂ)‖ := by
  obtain ⟨C, hC, hBound⟩ := filteredComplexVariance_uniform_bound k
  refine ⟨4 * (C + 1), by positivity, ?_⟩
  intro P hP hDegree u hu z hz
  have hDiff : DifferentiableOn ℂ (filteredComplexVariance P) (ball (u : ℂ) (1 / 4)) := by
    intro w hw
    have hw₁ : ‖w - (u : ℂ)‖ ≤ 1 / 4 := (show ‖w - (u : ℂ)‖ < 1 / 4 by
      simpa only [mem_ball, dist_eq_norm] using hw).le
    have hGeometry := complex_disk_real_geometry hu hw₁
    exact (filteredComplexVariance_analytic P hGeometry.1 hGeometry.2.1).differentiableAt.differentiableWithinAt
  have hMaps : MapsTo (filteredComplexVariance P) (ball (u : ℂ) (1 / 4))
      (closedBall (filteredComplexVariance P (u : ℂ)) ((C + 1) * filteredGaussianVariance P u)) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm]
    have hw₁ : ‖w - (u : ℂ)‖ ≤ 1 / 4 := (show ‖w - (u : ℂ)‖ < 1 / 4 by
      simpa only [mem_ball, dist_eq_norm] using hw).le
    have hNorm : ‖filteredComplexVariance P (u : ℂ)‖ = filteredGaussianVariance P u := by
      rw [filteredComplexVariance_ofReal, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (filteredGaussianVariance_positive hP hu)]
    calc
      _ ≤ ‖filteredComplexVariance P w‖ + ‖filteredComplexVariance P (u : ℂ)‖ := norm_sub_le _ _
      _ ≤ C * filteredGaussianVariance P u + filteredGaussianVariance P u :=
        add_le_add (hBound P hP hDegree u hu w hw₁) hNorm.le
      _ = _ := by ring
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hDiff hMaps
    (by simpa only [mem_ball, dist_eq_norm] using hz)
  rw [dist_eq_norm, dist_eq_norm, filteredComplexVariance_ofReal] at h
  exact h.trans_eq (by ring)

end KacFiniteMomentLimitSet
