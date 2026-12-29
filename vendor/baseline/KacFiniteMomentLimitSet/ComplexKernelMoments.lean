import KacFiniteMomentLimitSet.ComplexKacKernel
import KacFiniteMomentLimitSet.ComplexLocalAbel

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem complex_kac_kernel_square_sum {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) (n : ℕ) :
    (∑ j ∈ range (n + 1), ‖(Complex.cosh z)⁻¹ * Complex.tanh z ^ j‖ ^ 2) ≤ 16 := by
  let r := ‖Complex.tanh z‖
  have hr : 0 ≤ r := norm_nonneg _
  have hr₁ : r ≤ 1 := (complex_tanh_strip_lt_one hx hy).le
  have hSech := complex_sech_strip_bound hx hy
  have hT := (complex_tanh_strip_bounds hx hy).1
  have hExpSq : Real.exp (-z.re) ^ 2 = Real.exp (-2 * z.re) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hC : ‖(Complex.cosh z)⁻¹‖ ^ 2 ≤ 16 * (1 - r) := by
    have hSq := pow_le_pow_left₀ (norm_nonneg _) hSech 2
    rw [mul_pow, hExpSq] at hSq
    dsimp only [r]
    nlinarith only [hSq, hT]
  calc
    _ ≤ ∑ j ∈ range (n + 1), (16 * (1 - r)) * r ^ j := by
      apply sum_le_sum
      intro j _
      rw [norm_mul, mul_pow, norm_pow]
      have hP : (r ^ j) ^ 2 ≤ r ^ j := by
        nlinarith [pow_nonneg hr j, pow_le_one₀ hr hr₁ (n := j)]
      exact mul_le_mul hC hP (sq_nonneg _) (mul_nonneg (by norm_num) (sub_nonneg.mpr hr₁))
    _ = 16 * ((1 - r) * ∑ j ∈ range (n + 1), r ^ j) := by rw [← mul_sum]; ring
    _ ≤ 16 * 1 := mul_le_mul_of_nonneg_left (finite_geometric_moment_bounds hr hr₁ (n + 1)).1 (by norm_num)
    _ = 16 := mul_one _

theorem linear_exponential_decay_bound {t : ℝ} (_ht : 0 ≤ t) :
    (1 + t) * Real.exp (-t / 4) ≤ 4 := by
  have h : 1 + t ≤ 4 * Real.exp (t / 4) := by linarith only [Real.add_one_le_exp (t / 4)]
  calc
    _ ≤ (4 * Real.exp (t / 4)) * Real.exp (-t / 4) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = 4 := by rw [mul_assoc, ← Real.exp_add, show t / 4 + -t / 4 = 0 by ring, Real.exp_zero, mul_one]

theorem complex_kac_kernel_power_weight {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4)
    {α m₀ : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hm₀ : 0 ≤ m₀)
    (hm : m₀ ≤ Real.exp (2 * z.re)) (j : ℕ) :
    ‖(Complex.cosh z)⁻¹ * Complex.tanh z ^ j‖ * (m₀ + j) ^ α ≤
      8 * Real.exp ((2 * α - 1) * z.re) := by
  let t := (j : ℝ) * Real.exp (-2 * z.re)
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hFactor : Real.exp (2 * z.re) * (1 + t) = Real.exp (2 * z.re) + j := by
    dsimp only [t]
    rw [mul_add, mul_one]
    have hCancel : Real.exp (2 * z.re) * Real.exp (-2 * z.re) = 1 := by
      rw [← Real.exp_add, show 2 * z.re + -2 * z.re = 0 by ring, Real.exp_zero]
    nlinarith only [hCancel]
  have hPower : (m₀ + j) ^ α ≤ Real.exp (2 * z.re) ^ α * (1 + t) := by
    calc
      _ ≤ (Real.exp (2 * z.re) + j) ^ α := Real.rpow_le_rpow (by positivity) (by linarith only [hm]) hα
      _ = Real.exp (2 * z.re) ^ α * (1 + t) ^ α := by rw [← hFactor, Real.mul_rpow (Real.exp_pos _).le (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith only [ht] : 1 ≤ 1 + t) hα₁)
        (Real.rpow_nonneg (Real.exp_pos _).le _)
  have hKernel : ‖(Complex.cosh z)⁻¹ * Complex.tanh z ^ j‖ ≤
      2 * Real.exp (-z.re) * Real.exp (-t / 4) := by
    simpa only [t, neg_mul] using complex_kac_kernel_decay hx hy j
  have hDecay := linear_exponential_decay_bound ht
  calc
    _ ≤ (2 * Real.exp (-z.re) * Real.exp (-t / 4)) *
        (Real.exp (2 * z.re) ^ α * (1 + t)) :=
      mul_le_mul hKernel hPower (Real.rpow_nonneg (by positivity) _) (by positivity)
    _ = (2 * Real.exp (-z.re) * Real.exp (2 * z.re) ^ α) * ((1 + t) * Real.exp (-t / 4)) := by ring
    _ ≤ (2 * Real.exp (-z.re) * Real.exp (2 * z.re) ^ α) * 4 :=
      mul_le_mul_of_nonneg_left hDecay (by positivity)
    _ = _ := by
      rw [← Real.exp_mul, show (2 * Real.exp (-z.re) * Real.exp (2 * z.re * α)) * 4 =
        8 * (Real.exp (-z.re) * Real.exp (2 * z.re * α)) by ring, ← Real.exp_add]
      congr 2
      ring

theorem complex_kac_kernel_power_weight_enlarged {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4)
    {α m₀ : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hm₀ : 0 ≤ m₀)
    (hm : m₀ ≤ 16 * Real.exp (2 * z.re)) (j : ℕ) :
    ‖(Complex.cosh z)⁻¹ * Complex.tanh z ^ j‖ * (m₀ + j) ^ α ≤
      128 * Real.exp ((2 * α - 1) * z.re) := by
  have hScale : m₀ / 16 ≤ Real.exp (2 * z.re) := by linarith only [hm]
  have hPower : (m₀ + j) ^ α ≤ 16 * (m₀ / 16 + j) ^ α := by
    calc
      _ ≤ (16 * (m₀ / 16 + j)) ^ α := Real.rpow_le_rpow (by positivity)
        (by nlinarith only [Nat.cast_nonneg (α := ℝ) j]) hα
      _ = (16 : ℝ) ^ α * (m₀ / 16 + j) ^ α := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) hα₁)
        (Real.rpow_nonneg (by positivity) _)
  have h := mul_le_mul_of_nonneg_left (complex_kac_kernel_power_weight hx hy hα hα₁
    (by positivity : 0 ≤ m₀ / 16) hScale j) (show (0 : ℝ) ≤ 16 by norm_num)
  have hFirst := mul_le_mul_of_nonneg_left hPower (norm_nonneg ((Complex.cosh z)⁻¹ * Complex.tanh z ^ j))
  nlinarith only [h, hFirst]

end KacFiniteMomentLimitSet
