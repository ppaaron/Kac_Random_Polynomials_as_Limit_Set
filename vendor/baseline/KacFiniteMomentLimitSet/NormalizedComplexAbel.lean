import KacFiniteMomentLimitSet.ComplexKacKernel
import KacFiniteMomentLimitSet.ComplexLocalAbel

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem complex_sech_abel_sqrt_prefix {a : ℕ → ℂ} {n : ℕ} {z : ℂ} {S E : ℝ}
    (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) (hS : 0 ≤ S) (hE : 0 ≤ E)
    (hPrefix : ∀ k ≤ n, ‖∑ j ∈ range (k + 1), a j‖ ≤ S * Real.sqrt ((k : ℝ) + 1) + E) :
    ‖(Complex.cosh z)⁻¹ * ∑ j ∈ range (n + 1), a j * Complex.tanh z ^ j‖ ≤
      36 * S + 18 * Real.exp (-z.re) * E := by
  have hT := complex_tanh_strip_bounds hx hy
  have hz := complex_tanh_strip_lt_one hx hy
  let g := 1 - ‖Complex.tanh z‖
  have hg : 0 < g := sub_pos.mpr hz
  have hRoot : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg
  have hSector : ‖1 - Complex.tanh z‖ ≤ 8 * (1 - ‖Complex.tanh z‖) := by
    linarith [hT.1, hT.2]
  have hAbel := complex_abel_sqrt_prefix_bound hz hS hE (show (0 : ℝ) ≤ 8 by norm_num) hSector hPrefix
  norm_num only [show (8 : ℝ) + 1 = 9 by norm_num] at hAbel
  have hExpSq : Real.exp (-z.re) ^ 2 = Real.exp (-2 * z.re) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hExpRoot : Real.exp (-z.re) ≤ 2 * Real.sqrt g := by
    have hSq := Real.sq_sqrt hg.le
    dsimp only [g] at hSq ⊢
    nlinarith [hT.1, Real.sqrt_nonneg g, Real.exp_pos (-z.re)]
  have hSech := complex_sech_strip_bound hx hy
  have hSechRoot : ‖(Complex.cosh z)⁻¹‖ ≤ 4 * Real.sqrt g := by
    linarith only [hSech, hExpRoot]
  have hMain : ‖(Complex.cosh z)⁻¹‖ * (S / Real.sqrt g) ≤ 4 * S := by
    calc
      _ ≤ (4 * Real.sqrt g) * (S / Real.sqrt g) :=
        mul_le_mul_of_nonneg_right hSechRoot (div_nonneg hS hRoot.le)
      _ = _ := by field_simp
  have hError := mul_le_mul_of_nonneg_right hSech hE
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left hAbel (norm_nonneg _)).trans
  change ‖(Complex.cosh z)⁻¹‖ * (9 * (S / Real.sqrt g + E)) ≤ _
  nlinarith only [hMain, hError]

end KacFiniteMomentLimitSet
