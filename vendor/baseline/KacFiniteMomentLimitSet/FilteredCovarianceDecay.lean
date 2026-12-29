import KacFiniteMomentLimitSet.GaussianPolynomialKernel
import KacFiniteMomentLimitSet.PolynomialScaleComparison
import KacFiniteMomentLimitSet.TanhCrossScaleGeometry

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem polynomialGeometricSquare_nonneg (P : ℝ[X]) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ polynomialGeometricSquare P r := tsum_nonneg (fun _ => mul_nonneg (sq_nonneg _) (pow_nonneg hr _))

theorem filteredGaussianProcessL2_covariance_uniform_decay (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P Q : ℝ[X], P ≠ 0 → Q ≠ 0 → P.natDegree ≤ k → Q.natDegree ≤ k →
      ∀ u v : ℝ, 2 ≤ u → 2 ≤ v →
      |covariance (filteredGaussianProcessL2 P u) (filteredGaussianProcessL2 Q v) gaussianCoefficientMeasure| ≤
        C * Real.exp (-|u - v|) := by
  obtain ⟨B, hB, hRatio⟩ := polynomial_geometric_scale_ratio k
  have hOrdered : ∀ P Q : ℝ[X], P ≠ 0 → Q ≠ 0 → P.natDegree ≤ k → Q.natDegree ≤ k →
      ∀ u v : ℝ, 2 ≤ u → 2 ≤ v → u ≤ v →
      |covariance (filteredGaussianProcessL2 P u) (filteredGaussianProcessL2 Q v) gaussianCoefficientMeasure| ≤
        4 * B * Real.exp (-(v - u)) := by
    intro P Q hP hQ hPk hQk u v hu hv huv
    let m := gaussianCrossScale u v
    let M := Real.cosh u ^ 2
    let N := Real.cosh v ^ 2
    let r := Real.tanh u * Real.tanh v
    have hm : 2 ≤ m := gaussianCrossScale_ge_two hu hv
    have hM : 2 ≤ M := (gaussianTimeScale_bounds hu).1
    have hN : 2 ≤ N := (gaussianTimeScale_bounds hv).1
    have hm₀ : 0 < m := by linarith only [hm]
    have hM₀ : 0 < M := by linarith only [hM]
    have hN₀ : 0 < N := by linarith only [hN]
    have hr : 0 ≤ r := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (tanh_cross_bounds hu hv).1
    have hr₁ : r < 1 := (tanh_cross_bounds hu hv).2
    have hVP := filteredGaussianVariance_positive hP hu
    have hVQ := filteredGaussianVariance_positive hQ hv
    have hPM : polynomialGeometricSquare P (1 - M⁻¹) = filteredGaussianVariance P u := by
      rw [← (gaussianTimeScale_bounds hu).2]
      rfl
    have hQN : polynomialGeometricSquare Q (1 - N⁻¹) = filteredGaussianVariance Q v := by
      rw [← (gaussianTimeScale_bounds hv).2]
      rfl
    have hPBound := hRatio m M hm hM (gaussianCrossScale_le_left hu hv) P hP hPk
    have hQBound := hRatio m N hm hN (gaussianCrossScale_le_right hu hv) Q hQ hQk
    rw [gaussianCrossScale_reconstruct hu hv, hPM] at hPBound
    rw [gaussianCrossScale_reconstruct hu hv, hQN] at hQBound
    have hSquare :
        covariance (filteredGaussianProcessL2 P u) (filteredGaussianProcessL2 Q v) gaussianCoefficientMeasure ^ 2 ≤
          B ^ 2 * m ^ 2 / (M * N) := by
      calc
        _ ≤ (polynomialGeometricSquare P r * polynomialGeometricSquare Q r) /
            (filteredGaussianVariance P u * filteredGaussianVariance Q v) :=
          filteredGaussianProcessL2_covariance_square P Q hr hr₁
        _ = (polynomialGeometricSquare P r / filteredGaussianVariance P u) *
            (polynomialGeometricSquare Q r / filteredGaussianVariance Q v) := by ring
        _ ≤ (B * m / M) * (B * m / N) :=
          mul_le_mul hPBound hQBound
            (div_nonneg (polynomialGeometricSquare_nonneg Q hr) hVQ.le)
            (div_pos (mul_pos hB hm₀) hM₀).le
        _ = _ := by ring
    have hScale : m ≤ 2 * M := gaussianCrossScale_le_left hu hv
    have hSquareScale : B ^ 2 * m ^ 2 / (M * N) ≤ (2 * B * Real.cosh u / Real.cosh v) ^ 2 := by
      calc
        _ ≤ B ^ 2 * (2 * M) ^ 2 / (M * N) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hm₀.le hScale 2) (sq_nonneg _)) (mul_pos hM₀ hN₀).le
        _ = _ := by
          dsimp only [M, N]
          field_simp
          <;> ring
    have hAbs :
        |covariance (filteredGaussianProcessL2 P u) (filteredGaussianProcessL2 Q v) gaussianCoefficientMeasure| ≤
          2 * B * Real.cosh u / Real.cosh v := by
      have ht : 0 ≤ 2 * B * Real.cosh u / Real.cosh v := by positivity
      have hs := hSquare.trans hSquareScale
      nlinarith only [hs, ht,
        abs_nonneg (covariance (filteredGaussianProcessL2 P u) (filteredGaussianProcessL2 Q v) gaussianCoefficientMeasure),
        sq_abs (covariance (filteredGaussianProcessL2 P u) (filteredGaussianProcessL2 Q v) gaussianCoefficientMeasure)]
    have hExp := mul_le_mul_of_nonneg_left (cosh_ratio_exp_decay (by linarith only [hu]) huv)
      (mul_pos (by norm_num : (0 : ℝ) < 2) hB).le
    apply hAbs.trans
    calc
      2 * B * Real.cosh u / Real.cosh v = 2 * B * (Real.cosh u / Real.cosh v) := by ring
      _ ≤ 2 * B * (2 * Real.exp (-(v - u))) := hExp
      _ = _ := by ring
  refine ⟨4 * B, mul_pos (by norm_num) hB, ?_⟩
  intro P Q hP hQ hPk hQk u v hu hv
  rcases le_total u v with huv | hvu
  · have h := hOrdered P Q hP hQ hPk hQk u v hu hv huv
    simpa only [abs_of_nonpos (sub_nonpos.mpr huv), neg_sub] using h
  · have h := hOrdered Q P hQ hP hQk hPk v u hv hu hvu
    rw [covariance_comm] at h
    simpa only [abs_of_nonneg (sub_nonneg.mpr hvu)] using h

end KacFiniteMomentLimitSet
