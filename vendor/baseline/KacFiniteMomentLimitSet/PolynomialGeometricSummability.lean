import Mathlib

set_option autoImplicit false

open Polynomial Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem summable_abs_polynomial_geometric (P : ℝ[X]) {y : ℝ} (hy : |y| < 1) :
    Summable (fun n : ℕ => |P.eval (n : ℝ) * y ^ n|) := by
  have hPow (i : ℕ) : Summable (fun n : ℕ => (n : ℝ) ^ i * |y| ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one i (by simpa only [Real.norm_eq_abs, abs_abs] using hy)
  have hBound : Summable (fun n : ℕ => ∑ i ∈ range (P.natDegree + 1), |P.coeff i| * ((n : ℝ) ^ i * |y| ^ n)) :=
    summable_sum (fun i _ => (hPow i).mul_left _)
  apply hBound.of_nonneg_of_le (fun _ => abs_nonneg _)
  intro n
  rw [abs_mul, abs_pow]
  calc
    _ ≤ (∑ i ∈ range (P.natDegree + 1), |P.coeff i| * (n : ℝ) ^ i) * |y| ^ n := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (abs_nonneg _) _)
      rw [Polynomial.eval_eq_sum_range]
      have h := Finset.abs_sum_le_sum_abs (fun i => P.coeff i * (n : ℝ) ^ i) (range (P.natDegree + 1))
      simpa only [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))] using h
    _ = _ := by rw [sum_mul]; apply sum_congr rfl; intro i _; ring

theorem summable_abs_polynomial_geometric_div (P : ℝ[X]) {y : ℝ} (hy : |y| < 1) (s : ℝ) :
    Summable (fun n : ℕ => |P.eval (n : ℝ) * y ^ n / s|) := by
  have h := (summable_abs_polynomial_geometric P hy).mul_right (|s|⁻¹)
  convert h using 1
  funext n
  rw [abs_div, div_eq_mul_inv]

end KacFiniteMomentLimitSet
