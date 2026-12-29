import KacFiniteMomentLimitSet.FilteredGaussianProcess
import KacFiniteMomentLimitSet.GaussianWeightedOperations
import KacFiniteMomentLimitSet.PolynomialScaleNorm

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611
open scoped RealInnerProductSpace

namespace KacFiniteMomentLimitSet

noncomputable def gaussianPolynomialKernelL2 (P : ℝ[X]) (r : ℝ) : Lp ℝ 2 gaussianCoefficientMeasure :=
  gaussianWeightedSeriesL2 (fun n => P.eval (n : ℝ) * Real.sqrt r ^ n)

theorem gaussianPolynomialKernel_absolute_summable (P : ℝ[X]) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    Summable (fun n : ℕ => |P.eval (n : ℝ) * Real.sqrt r ^ n|) := by
  apply summable_abs_polynomial_geometric
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.sqrt_lt hr (by norm_num : (0 : ℝ) ≤ 1)).mpr (by simpa only [one_pow] using hr₁)

theorem gaussianPolynomialKernelL2_inner (P Q : ℝ[X]) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    ⟪gaussianPolynomialKernelL2 P r, gaussianPolynomialKernelL2 Q r⟫ =
      ∑' n : ℕ, P.eval (n : ℝ) * Q.eval (n : ℝ) * r ^ n := by
  rw [gaussianPolynomialKernelL2, gaussianPolynomialKernelL2, gaussianWeightedSeriesL2_inner
    (gaussianPolynomialKernel_absolute_summable P hr hr₁) (gaussianPolynomialKernel_absolute_summable Q hr hr₁)]
  apply tsum_congr
  intro n
  have hPower : Real.sqrt r ^ n * Real.sqrt r ^ n = r ^ n := by
    rw [← mul_pow, ← pow_two, Real.sq_sqrt hr]
  calc
    _ = P.eval (n : ℝ) * Q.eval (n : ℝ) * (Real.sqrt r ^ n * Real.sqrt r ^ n) := by ring
    _ = _ := by rw [hPower]

theorem gaussianPolynomialKernelL2_norm_sq (P : ℝ[X]) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    ‖gaussianPolynomialKernelL2 P r‖ ^ 2 = polynomialGeometricSquare P r := by
  rw [← real_inner_self_eq_norm_sq, gaussianPolynomialKernelL2_inner P P hr hr₁]
  simp only [polynomialGeometricSquare, pow_two]

theorem polynomial_geometric_cauchy (P Q : ℝ[X]) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    (∑' n : ℕ, P.eval (n : ℝ) * Q.eval (n : ℝ) * r ^ n) ^ 2 ≤
      polynomialGeometricSquare P r * polynomialGeometricSquare Q r := by
  have h := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm (gaussianPolynomialKernelL2 P r) (gaussianPolynomialKernelL2 Q r)) 2
  rw [sq_abs, mul_pow, gaussianPolynomialKernelL2_inner P Q hr hr₁,
    gaussianPolynomialKernelL2_norm_sq P hr hr₁, gaussianPolynomialKernelL2_norm_sq Q hr hr₁] at h
  exact h

theorem filteredGaussianVariance_nonneg (P : ℝ[X]) (u : ℝ) : 0 ≤ filteredGaussianVariance P u :=
  tsum_nonneg (fun _ => mul_nonneg (sq_nonneg _) (pow_nonneg (sq_nonneg _) _))

theorem filteredGaussianProcessL2_covariance_kernel (P Q : ℝ[X]) (u v : ℝ) :
    covariance (filteredGaussianProcessL2 P u) (filteredGaussianProcessL2 Q v) gaussianCoefficientMeasure =
      (∑' n : ℕ, P.eval (n : ℝ) * Q.eval (n : ℝ) * (Real.tanh u * Real.tanh v) ^ n) /
        (Real.sqrt (filteredGaussianVariance P u) * Real.sqrt (filteredGaussianVariance Q v)) := by
  rw [filteredGaussianProcessL2_covariance, ← tsum_div_const]
  apply tsum_congr
  intro n
  simp only [filteredGaussianWeight, mul_pow, div_eq_mul_inv, mul_inv]
  ring

theorem filteredGaussianProcessL2_covariance_square (P Q : ℝ[X]) {u v : ℝ}
    (hr : 0 ≤ Real.tanh u * Real.tanh v) (hr₁ : Real.tanh u * Real.tanh v < 1) :
    covariance (filteredGaussianProcessL2 P u) (filteredGaussianProcessL2 Q v) gaussianCoefficientMeasure ^ 2 ≤
      (polynomialGeometricSquare P (Real.tanh u * Real.tanh v) *
        polynomialGeometricSquare Q (Real.tanh u * Real.tanh v)) /
          (filteredGaussianVariance P u * filteredGaussianVariance Q v) := by
  rw [filteredGaussianProcessL2_covariance_kernel, div_pow, mul_pow,
    Real.sq_sqrt (filteredGaussianVariance_nonneg P u), Real.sq_sqrt (filteredGaussianVariance_nonneg Q v)]
  exact div_le_div_of_nonneg_right (polynomial_geometric_cauchy P Q hr hr₁)
    (mul_nonneg (filteredGaussianVariance_nonneg P u) (filteredGaussianVariance_nonneg Q v))

end KacFiniteMomentLimitSet
