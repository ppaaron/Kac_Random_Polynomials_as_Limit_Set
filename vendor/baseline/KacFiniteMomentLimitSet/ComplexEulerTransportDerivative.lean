import KacFiniteMomentLimitSet.FilteredComplexCoefficients

set_option autoImplicit false

open Polynomial

namespace KacFiniteMomentLimitSet

theorem hasDerivAt_complex_tanh_reciprocal {z : ℂ} (hc : Complex.cosh z ≠ 0) :
    HasDerivAt Complex.tanh ((Complex.cosh z)⁻¹ ^ 2) z := by
  convert (Complex.hasDerivAt_sinh z).div (Complex.hasDerivAt_cosh z) hc using 1
  field_simp
  linear_combination -Complex.cosh_sq_sub_sinh_sq z

noncomputable def complexEulerTransportCoefficientDerivative (j q : ℕ) (z : ℂ) : ℂ :=
  ((2 * j + 1 : ℕ) : ℂ) * Complex.cosh z ^ (2 * j) * Complex.sinh z *
      aeval (Complex.tanh z) (eulerTransportPolynomial j q) +
    Complex.cosh z ^ (2 * j + 1) *
      (aeval (Complex.tanh z) (derivative (eulerTransportPolynomial j q)) * (Complex.cosh z)⁻¹ ^ 2)

theorem hasDerivAt_complexEulerTransportCoefficient (j q : ℕ) {z : ℂ}
    (hc : Complex.cosh z ≠ 0) :
    HasDerivAt (complexEulerTransportCoefficient j q) (complexEulerTransportCoefficientDerivative j q z) z := by
  have hEval := ((eulerTransportPolynomial j q).hasDerivAt_aeval (Complex.tanh z)).comp z
    (hasDerivAt_complex_tanh_reciprocal hc)
  exact ((Complex.hasDerivAt_cosh z).pow (2 * j + 1)).mul hEval

theorem complexEulerTransportCoefficient_above_order (j q : ℕ) (h : j < q) (z : ℂ) :
    complexEulerTransportCoefficient j q z = 0 := by
  rw [complexEulerTransportCoefficient, eulerTransportPolynomial_above_order j q h, map_zero, mul_zero]

theorem complexEulerTransportCoefficientDerivative_above_order (j q : ℕ) (h : j < q) (z : ℂ) :
    complexEulerTransportCoefficientDerivative j q z = 0 := by
  simp only [complexEulerTransportCoefficientDerivative, eulerTransportPolynomial_above_order j q h,
    derivative_zero, map_zero, mul_zero, zero_mul, add_zero]

theorem complexEulerTransportCoefficient_succ (j q : ℕ) {z : ℂ} (hc : Complex.cosh z ≠ 0) :
    complexEulerTransportCoefficient (j + 1) q z =
      (Complex.tanh z * Complex.cosh z ^ 2) * complexEulerTransportCoefficientDerivative j q z +
        if q = 0 then 0 else
          (Complex.tanh z * Complex.cosh z ^ 2) * complexEulerTransportCoefficient j (q - 1) z := by
  have hs : Complex.sinh z = Complex.tanh z * Complex.cosh z := by
    rw [Complex.tanh, div_mul_cancel₀ _ hc]
  have hEval : aeval (Complex.tanh z) (eulerTransportPolynomial (j + 1) q) =
      ((2 * j + 1 : ℕ) : ℂ) * Complex.tanh z ^ 2 * aeval (Complex.tanh z) (eulerTransportPolynomial j q) +
        Complex.tanh z * (1 - Complex.tanh z ^ 2) * aeval (Complex.tanh z) (derivative (eulerTransportPolynomial j q)) +
        if q = 0 then 0 else Complex.tanh z * aeval (Complex.tanh z) (eulerTransportPolynomial j (q - 1)) := by
    rw [eulerTransportPolynomial]
    by_cases hq : q = 0 <;> simp [hq]
  simp only [complexEulerTransportCoefficient, complexEulerTransportCoefficientDerivative, hEval]
  rw [hs, show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add,
    show Complex.cosh z ^ (2 * j + 1) = Complex.cosh z ^ (2 * j) * Complex.cosh z from pow_succ _ _]
  have ht : Complex.cosh z ^ 2 * (1 - Complex.tanh z ^ 2) = 1 := by
    rw [Complex.tanh]
    field_simp
    linear_combination Complex.cosh_sq_sub_sinh_sq z
  by_cases hq : q = 0
  · subst q
    simp only [ite_true]
    field_simp
    linear_combination (Complex.cosh z ^ (2 * j) * Complex.cosh z * Complex.tanh z *
      aeval (Complex.tanh z) (derivative (eulerTransportPolynomial j 0))) * ht
  · simp only [if_neg hq]
    field_simp
    linear_combination (Complex.tanh z *
      aeval (Complex.tanh z) (derivative (eulerTransportPolynomial j q))) * ht

end KacFiniteMomentLimitSet
