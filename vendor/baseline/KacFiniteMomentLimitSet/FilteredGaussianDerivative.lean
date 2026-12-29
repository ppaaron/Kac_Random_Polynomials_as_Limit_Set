import KacFiniteMomentLimitSet.PolynomialTanhDerivative
import KacFiniteMomentLimitSet.GaussianWeightedOperations

set_option autoImplicit false

open Polynomial MeasureTheory KacLimitSet2611
open scoped RealInnerProductSpace

namespace KacFiniteMomentLimitSet

theorem polynomialGaussianSeriesL2_self_inner (P : ℝ[X]) (u : ℝ) :
    ⟪polynomialGaussianSeriesL2 P u, polynomialGaussianSeriesL2 P u⟫ = filteredGaussianVariance P u := by
  rw [polynomialGaussianSeriesL2, gaussianWeightedSeriesL2_inner
    (summable_abs_polynomial_geometric P (Real.abs_tanh_lt_one u))
    (summable_abs_polynomial_geometric P (Real.abs_tanh_lt_one u))]
  apply tsum_congr
  intro n
  change (P.eval (n : ℝ) * Real.tanh u ^ n) * (P.eval (n : ℝ) * Real.tanh u ^ n) =
    P.eval (n : ℝ) ^ 2 * (Real.tanh u ^ 2) ^ n
  rw [← pow_two, mul_pow]
  congr 1
  rw [← pow_mul, ← pow_mul, Nat.mul_comm n 2]

theorem hasDerivAt_filteredGaussianVariance (P : ℝ[X]) (u : ℝ) :
    HasDerivAt (filteredGaussianVariance P)
      (2 * ⟪polynomialGaussianSeriesL2 P u, polynomialGaussianDerivativeL2 P u⟫) u := by
  have h := (hasDerivAt_polynomialGaussianSeriesL2 P u).inner ℝ (hasDerivAt_polynomialGaussianSeriesL2 P u)
  simp only [polynomialGaussianSeriesL2_self_inner] at h
  convert h using 1
  rw [real_inner_comm (polynomialGaussianDerivativeL2 P u)]
  ring

theorem filteredGaussianProcessL2_eq_smul (P : ℝ[X]) (u : ℝ) :
    filteredGaussianProcessL2 P u = (Real.sqrt (filteredGaussianVariance P u))⁻¹ • polynomialGaussianSeriesL2 P u := by
  unfold filteredGaussianProcessL2 filteredGaussianWeight polynomialGaussianSeriesL2
  have hWeight : (fun n : ℕ => P.eval (n : ℝ) * Real.tanh u ^ n / Real.sqrt (filteredGaussianVariance P u)) =
      (fun n : ℕ => (Real.sqrt (filteredGaussianVariance P u))⁻¹ * (P.eval (n : ℝ) * Real.tanh u ^ n)) := by
    funext n
    ring
  rw [hWeight, gaussianWeightedSeriesL2_const_mul]

noncomputable def filteredGaussianDerivativeL2 (P : ℝ[X]) (u : ℝ) : Lp ℝ 2 gaussianCoefficientMeasure :=
  (Real.sqrt (filteredGaussianVariance P u))⁻¹ •
    (polynomialGaussianDerivativeL2 P u -
      (⟪polynomialGaussianSeriesL2 P u, polynomialGaussianDerivativeL2 P u⟫ / filteredGaussianVariance P u) •
        polynomialGaussianSeriesL2 P u)

theorem hasDerivAt_filteredGaussianProcessL2 {P : ℝ[X]} (hP : P ≠ 0) {u : ℝ} (hu : 2 ≤ u) :
    HasDerivAt (filteredGaussianProcessL2 P) (filteredGaussianDerivativeL2 P u) u := by
  have hV := filteredGaussianVariance_positive hP hu
  have hSqrt : 0 < Real.sqrt (filteredGaussianVariance P u) := Real.sqrt_pos.mpr hV
  have h := (((hasDerivAt_filteredGaussianVariance P u).sqrt hV.ne').inv hSqrt.ne').smul
    (hasDerivAt_polynomialGaussianSeriesL2 P u)
  have hScalar :
      -(2 * ⟪polynomialGaussianSeriesL2 P u, polynomialGaussianDerivativeL2 P u⟫ /
        (2 * Real.sqrt (filteredGaussianVariance P u))) / Real.sqrt (filteredGaussianVariance P u) ^ 2 =
      -((Real.sqrt (filteredGaussianVariance P u))⁻¹ *
        (⟪polynomialGaussianSeriesL2 P u, polynomialGaussianDerivativeL2 P u⟫ / filteredGaussianVariance P u)) := by
    rw [Real.sq_sqrt hV.le]
    field_simp
  convert h using 1
  · funext x
    exact filteredGaussianProcessL2_eq_smul P x
  · rw [hScalar]
    simp only [filteredGaussianDerivativeL2, smul_sub, smul_smul, Pi.inv_apply]
    module

theorem filteredGaussianProcessL2_derivative_orthogonal {P : ℝ[X]} (hP : P ≠ 0) {u : ℝ} (hu : 2 ≤ u) :
    ⟪filteredGaussianProcessL2 P u, filteredGaussianDerivativeL2 P u⟫ = 0 := by
  rw [filteredGaussianProcessL2_eq_smul, filteredGaussianDerivativeL2,
    real_inner_smul_left, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    polynomialGaussianSeriesL2_self_inner, div_mul_cancel₀ _ (filteredGaussianVariance_positive hP hu).ne', sub_self,
    mul_zero, mul_zero]

end KacFiniteMomentLimitSet
