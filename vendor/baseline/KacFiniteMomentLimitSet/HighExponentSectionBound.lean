import KacFiniteMomentLimitSet.GaussianTailGeometry
import KacFiniteMomentLimitSet.ComplexSectionDerivative

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem high_exponent_complex_section_bound (a : ℕ → ℝ) {n m : ℕ} {A U : ℝ}
    (hA : 0 ≤ A) (hZero : ∀ j < m, a j = 0) (hBound : ∀ j ≤ n, |a j| ≤ A)
    {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) (hz : z.re ≤ U) :
    ‖complexNormalizedSection a n z‖ ≤
      2 * ((n : ℝ) + 1) * A * Real.exp (-(m : ℝ) * Real.exp (-2 * U) / 4) := by
  have hSech : ‖(Complex.cosh z)⁻¹‖ ≤ 2 := by
    have h := complex_sech_strip_bound hx hy
    have hE : Real.exp (-z.re) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
    linarith only [h, hE]
  have hTerm (j : ℕ) (hj : j ∈ range (n + 1)) :
      ‖(a j : ℂ) * Complex.tanh z ^ j‖ ≤ A * Real.exp (-(m : ℝ) * Real.exp (-2 * U) / 4) := by
    by_cases hjm : j < m
    · rw [hZero j hjm, Complex.ofReal_zero, zero_mul, norm_zero]
      positivity
    have hM : (m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega)
    have hE : Real.exp (-2 * U) ≤ Real.exp (-2 * z.re) := Real.exp_le_exp.mpr (by linarith only [hz])
    have hProd := mul_le_mul hM hE (Real.exp_pos _).le (Nat.cast_nonneg j)
    have hDecay : Real.exp (-(j : ℝ) * Real.exp (-2 * z.re) / 4) ≤
        Real.exp (-(m : ℝ) * Real.exp (-2 * U) / 4) :=
      Real.exp_le_exp.mpr (by nlinarith only [hProd])
    have hPower := (complex_tanh_strip_power_decay hx hy j).trans hDecay
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hBound j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) hPower
      (pow_nonneg (norm_nonneg _) _) hA
  unfold complexNormalizedSection
  rw [norm_mul]
  calc
    _ ≤ 2 * (∑ j ∈ range (n + 1), ‖(a j : ℂ) * Complex.tanh z ^ j‖) :=
      mul_le_mul hSech (norm_sum_le _ _) (norm_nonneg _) (by norm_num)
    _ ≤ 2 * (∑ _j ∈ range (n + 1), A * Real.exp (-(m : ℝ) * Real.exp (-2 * U) / 4)) := by
      apply mul_le_mul_of_nonneg_left (sum_le_sum hTerm) (by norm_num)
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

end KacFiniteMomentLimitSet
