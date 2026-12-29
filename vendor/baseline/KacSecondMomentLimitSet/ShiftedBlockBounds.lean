import KacSecondMomentLimitSet.PrefixTaylorBounds
import KacFiniteMomentLimitSet.ComplexKacKernel

set_option autoImplicit false

open Polynomial Metric Set Finset KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

noncomputable def shiftedBlockPolynomial (a : ℕ → ℂ) (l n : ℕ) : ℂ[X] :=
  Polynomial.X ^ l * prefixPolynomial a n

theorem shiftedBlockPolynomial_eval (a : ℕ → ℂ) (l n : ℕ) (y : ℂ) :
    (shiftedBlockPolynomial a l n).eval y = y ^ l * (prefixPolynomial a n).eval y := by
  simp only [shiftedBlockPolynomial, eval_mul, eval_pow, eval_X]

theorem complex_near_one_power_bound {m : ℝ} (hm : 0 < m) {l : ℕ}
    (hl : (l : ℝ) ≤ 2 * m) {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / m) : ‖z‖ ^ l ≤ Real.exp 2 := by
  have hNorm : ‖z‖ ≤ 1 + 1 / m := by
    have hh := norm_add_le (z - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at hh
    linarith only [hh, hz]
  have hNormExp : ‖z‖ ≤ Real.exp (1 / m) := by
    have hh := Real.add_one_le_exp (1 / m)
    linarith only [hNorm, hh]
  refine (pow_le_pow_left₀ (norm_nonneg z) hNormExp l).trans ?_
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hh := (div_le_iff₀ hm).mpr hl
  simpa [div_eq_mul_inv, mul_comm] using hh

theorem shifted_block_disk_bound {a : ℕ → ℂ} {l n : ℕ} {m H : ℝ}
    (hm : 0 < m) (hH : 0 ≤ H) (hDegree : ((l + n : ℕ) : ℝ) ≤ 2 * m)
    (hPrefix : ∀ k ≤ n, ‖∑ j ∈ range (k + 1), a j‖ ≤ H)
    {y : ℂ} (hy : ‖y - 1‖ ≤ 1 / m) :
    ‖(shiftedBlockPolynomial a l n).eval y‖ ≤ 3 * Real.exp 4 * H := by
  have hl : (l : ℝ) ≤ 2 * m := (Nat.cast_le.mpr (Nat.le_add_right l n)).trans hDegree
  have hn : (n : ℝ) ≤ 2 * m := (Nat.cast_le.mpr (Nat.le_add_left n l)).trans hDegree
  have hPow := complex_near_one_power_bound hm hl hy
  have hPoly := complex_prefix_polynomial_disk_bound hm hH hn hPrefix hy
  rw [← prefixPolynomial_eval] at hPoly
  rw [shiftedBlockPolynomial_eval, norm_mul, norm_pow]
  have hh := mul_le_mul hPow hPoly (norm_nonneg _) (Real.exp_pos 2).le
  refine hh.trans_eq ?_
  have hExp : Real.exp (2 : ℝ) * Real.exp 2 = Real.exp 4 := by rw [← Real.exp_add]; norm_num
  calc
    _ = 3 * (Real.exp 2 * Real.exp 2) * H := by ring
    _ = _ := by rw [hExp]

theorem shifted_block_taylor_remainder_bound {a : ℕ → ℂ} {l n : ℕ} {m H : ℝ}
    (hm : 0 < m) (hH : 0 ≤ H) (hDegree : ((l + n : ℕ) : ℝ) ≤ 2 * m)
    (hPrefix : ∀ k ≤ n, ‖∑ j ∈ range (k + 1), a j‖ ≤ H)
    (q : ℕ) (y : ℂ) (hy : m * ‖y - 1‖ ≤ 1 / 2) :
    ‖(shiftedBlockPolynomial a l n).eval y -
      (polynomialTaylorTruncation (shiftedBlockPolynomial a l n) 1 q).eval y‖ ≤
      (6 * Real.exp 4 * H) * (m * ‖y - 1‖) ^ (q + 1) := by
  have hSphere (z : ℂ) (hz : z ∈ sphere (1 : ℂ) (1 / m)) :
      ‖(shiftedBlockPolynomial a l n).eval z‖ ≤ 3 * Real.exp 4 * H :=
    shifted_block_disk_bound hm hH hDegree hPrefix (mem_sphere_iff_norm.mp hz).le
  have hCoeff (r : ℕ) : ‖((shiftedBlockPolynomial a l n).taylor 1).coeff r‖ ≤ (3 * Real.exp 4 * H) * m ^ r := by
    refine (polynomial_taylor_coefficient_cauchy_bound (shiftedBlockPolynomial a l n) (by positivity) hSphere r).trans_eq ?_
    rw [one_div_pow, div_div_eq_mul_div, div_one]
  have hTail := polynomial_geometric_remainder_bound ((shiftedBlockPolynomial a l n).taylor 1)
    (show 0 ≤ 3 * Real.exp 4 * H by positivity) hm.le hCoeff q (y - 1) hy
  rw [Polynomial.taylor_eval_sub, ← polynomialTaylorTruncation_eval] at hTail
  exact hTail.trans_eq (by ring)

theorem shifted_block_sech_decay {a : ℕ → ℂ} {l n : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hPrefix : ∀ k ≤ n, ‖∑ j ∈ range (k + 1), a j‖ ≤ H)
    {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) :
    ‖(Complex.cosh z)⁻¹ * (shiftedBlockPolynomial a l n).eval (Complex.tanh z)‖ ≤
      18 * H * Real.exp (-z.re) * Real.exp (-(l : ℝ) * Real.exp (-2 * z.re) / 4) := by
  have hT := complex_tanh_strip_bounds hx hy
  have hSector : ‖1 - Complex.tanh z‖ ≤ 8 * (1 - ‖Complex.tanh z‖) := by linarith only [hT.1, hT.2]
  have hP : ∀ k ≤ n, ‖∑ j ∈ range (k + 1), a j‖ ≤ 0 * Real.sqrt ((k : ℝ) + 1) + H := by
    simpa only [zero_mul, zero_add] using hPrefix
  have hAbel := complex_abel_sqrt_prefix_bound (complex_tanh_strip_lt_one hx hy)
    (by norm_num : (0 : ℝ) ≤ 0) hH (by norm_num : (0 : ℝ) ≤ 8) hSector hP
  have hPoly : ‖(prefixPolynomial a n).eval (Complex.tanh z)‖ ≤ 9 * H := by
    simpa only [prefixPolynomial_eval, zero_div, zero_add, show (8 : ℝ) + 1 = 9 by norm_num] using hAbel
  rw [shiftedBlockPolynomial_eval, ← mul_assoc, norm_mul]
  have hMul := mul_le_mul (complex_kac_kernel_decay hx hy l) hPoly (norm_nonneg _)
    (show 0 ≤ 2 * Real.exp (-z.re) * Real.exp (-(l : ℝ) * Real.exp (-2 * z.re) / 4) by positivity)
  exact hMul.trans_eq (by ring)

end KacSecondMomentLimitSet
