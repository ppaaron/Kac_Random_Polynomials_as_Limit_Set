import KacSecondMomentLimitSet.GeometricSquareMass
import KacFiniteMomentLimitSet.ComplexKacKernel

set_option autoImplicit false

open Finset KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem complex_kac_kernel_norm_summable {z : ℂ}
    (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1/4) :
    Summable (fun j : ℕ => ‖(Complex.cosh z)⁻¹ * Complex.tanh z^j‖) := by
  simpa only [norm_mul,norm_pow] using
    (summable_geometric_of_lt_one (norm_nonneg _) (complex_tanh_strip_lt_one hx hy)).mul_left
      ‖(Complex.cosh z)⁻¹‖

theorem complex_kac_kernel_square_mass {z : ℂ}
    (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1/4) :
    (∑' j : ℕ, ‖(Complex.cosh z)⁻¹ * Complex.tanh z^j‖^2) ≤ 16 := by
  simp only [norm_mul,norm_pow]
  apply geometric_square_mass_le (norm_nonneg _) (complex_tanh_strip_lt_one hx hy)
    (by positivity : 0 < Real.exp (-2*z.re)/4)
    (by linarith [(complex_tanh_strip_bounds hx hy).1]) (by norm_num)
  have hS := complex_sech_strip_bound hx hy
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hS 2
  have hExp : (2*Real.exp (-z.re))^2 = 16*(Real.exp (-2*z.re)/4) := by
    rw [mul_pow,←Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show (2 : ℝ)*(-z.re) = -2*z.re by ring]
    ring
  exact hSq.trans_eq hExp

theorem complex_kac_kernel_low_square_mass {z : ℂ}
    (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1/4) (m : ℕ) :
    (∑ j ∈ range m, ‖(Complex.cosh z)⁻¹ * Complex.tanh z^j‖^2) ≤
      4*(m : ℝ)*Real.exp (-2*z.re) := by
  simp only [norm_mul,norm_pow]
  have hLow := geometric_square_low_mass_le ‖(Complex.cosh z)⁻¹‖ ‖Complex.tanh z‖ m
    (norm_nonneg _) (complex_tanh_strip_lt_one hx hy).le
  have hSq := pow_le_pow_left₀ (norm_nonneg _) (complex_sech_strip_bound hx hy) 2
  have hExp : (2*Real.exp (-z.re))^2 = 4*Real.exp (-2*z.re) := by
    rw [mul_pow,←Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    congr 1
    congr 1
    ring
  rw [hExp] at hSq
  exact hLow.trans ((mul_le_mul_of_nonneg_left hSq (Nat.cast_nonneg m)).trans_eq (by ring))

theorem complex_kac_kernel_tail_square_mass {z : ℂ}
    (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1/4) (m : ℕ) :
    (∑' j : ℕ, ‖(Complex.cosh z)⁻¹ * Complex.tanh z^(m+j)‖^2) ≤
      16*Real.exp (-(m : ℝ)*Real.exp (-2*z.re)/2) := by
  have hBase : ‖Complex.tanh z‖ ≤ Real.exp (-Real.exp (-2*z.re)/4) := by
    linarith [(complex_tanh_strip_bounds hx hy).1,Real.add_one_le_exp (-Real.exp (-2*z.re)/4)]
  have hPow : ‖Complex.tanh z‖^m ≤ Real.exp (-(m : ℝ)*Real.exp (-2*z.re)/4) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hBase m).trans_eq ?_
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  have hPowSq : (‖Complex.tanh z‖^m)^2 ≤ Real.exp (-(m : ℝ)*Real.exp (-2*z.re)/2) := by
    refine (pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) hPow 2).trans_eq ?_
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  simp only [norm_mul,norm_pow]
  rw [geometric_square_tail_mass _ _ _ (norm_nonneg _) (complex_tanh_strip_lt_one hx hy)]
  have hFull := complex_kac_kernel_square_mass hx hy
  simp only [norm_mul,norm_pow] at hFull
  calc
    _ ≤ (‖Complex.tanh z‖^m)^2*16 := mul_le_mul_of_nonneg_left hFull (sq_nonneg _)
    _ ≤ Real.exp (-(m : ℝ)*Real.exp (-2*z.re)/2)*16 := mul_le_mul_of_nonneg_right hPowSq (by norm_num)
    _ = _ := mul_comm _ _

end KacSecondMomentLimitSet
