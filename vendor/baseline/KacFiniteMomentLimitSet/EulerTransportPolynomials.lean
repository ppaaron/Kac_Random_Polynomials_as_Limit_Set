import Mathlib

set_option autoImplicit false

open Polynomial

namespace KacFiniteMomentLimitSet

noncomputable def eulerTransportPolynomial : ℕ → ℕ → ℝ[X]
  | 0, q => if q = 0 then 1 else 0
  | j + 1, q => C ((2 * j + 1 : ℕ) : ℝ) * X ^ 2 * eulerTransportPolynomial j q +
      X * (1 - X ^ 2) * derivative (eulerTransportPolynomial j q) +
      if q = 0 then 0 else X * eulerTransportPolynomial j (q - 1)

theorem eulerTransportPolynomial_above_order (j q : ℕ) (h : j < q) :
    eulerTransportPolynomial j q = 0 := by
  induction j generalizing q with
  | zero =>
    rw [eulerTransportPolynomial, if_neg (by omega)]
  | succ j ih =>
    rw [eulerTransportPolynomial, ih q (by omega), derivative_zero, mul_zero, mul_zero, zero_add,
      zero_add, if_neg (by omega), ih (q - 1) (by omega), mul_zero]

theorem eulerTransportPolynomial_diagonal (j : ℕ) : eulerTransportPolynomial j j = X ^ j := by
  induction j with
  | zero => simp [eulerTransportPolynomial]
  | succ j ih =>
    rw [eulerTransportPolynomial, eulerTransportPolynomial_above_order j (j + 1) (Nat.lt_succ_self _),
      derivative_zero, mul_zero, mul_zero, zero_add, zero_add, if_neg (Nat.succ_ne_zero j),
      Nat.add_sub_cancel, ih, pow_succ']

theorem eulerTransportPolynomial_eval_succ (j q : ℕ) (x : ℝ) :
    (eulerTransportPolynomial (j + 1) q).eval x =
      ((2 * j + 1 : ℕ) : ℝ) * x ^ 2 * (eulerTransportPolynomial j q).eval x +
        x * (1 - x ^ 2) * (derivative (eulerTransportPolynomial j q)).eval x +
        if q = 0 then 0 else x * (eulerTransportPolynomial j (q - 1)).eval x := by
  rw [eulerTransportPolynomial]
  by_cases hq : q = 0 <;> simp [hq]

noncomputable def eulerTransportCoefficient (j q : ℕ) (u : ℝ) : ℝ :=
  Real.cosh u ^ (2 * j + 1) * (eulerTransportPolynomial j q).eval (Real.tanh u)

theorem eulerTransportCoefficient_above_order (j q : ℕ) (h : j < q) (u : ℝ) :
    eulerTransportCoefficient j q u = 0 := by
  rw [eulerTransportCoefficient, eulerTransportPolynomial_above_order j q h, eval_zero, mul_zero]

theorem eulerTransportCoefficient_diagonal_positive (j : ℕ) {u : ℝ} (hu : 0 < u) :
    0 < eulerTransportCoefficient j j u := by
  have hy : 0 < Real.tanh u := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hu) (Real.cosh_pos u)
  rw [eulerTransportCoefficient, eulerTransportPolynomial_diagonal, eval_pow, eval_X]
  exact mul_pos (pow_pos (Real.cosh_pos u) _) (pow_pos hy _)

end KacFiniteMomentLimitSet
