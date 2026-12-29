import KacSecondMomentLimitSet.ComplexKacSquareMass
import KacSecondMomentLimitSet.MaskedGaussianAnalytic

set_option autoImplicit false

open Finset KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem masked_gaussian_kac_weight_norm_le (A : Set ℕ) (z : ℂ) (j : ℕ) :
    ‖maskedGaussianKacWeight A z j‖ ≤ ‖(Complex.cosh z)⁻¹*Complex.tanh z^j‖ := by
  classical
  by_cases hj : j ∈ A <;> simp [maskedGaussianKacWeight,hj] <;> positivity

theorem masked_gaussian_kac_weight_summable (A : Set ℕ) {z : ℂ}
    (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1/4) :
    Summable (fun j : ℕ => ‖maskedGaussianKacWeight A z j‖) :=
  (complex_kac_kernel_norm_summable hx hy).of_nonneg_of_le (fun _ => norm_nonneg _)
    (masked_gaussian_kac_weight_norm_le A z)

theorem masked_gaussian_outside_square_mass {z : ℂ}
    (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1/4) {m M : ℕ} (hmM : m ≤ M) :
    (∑' j : ℕ, ‖maskedGaussianKacWeight {i | i < m ∨ M ≤ i} z j‖^2) ≤
      4*(m : ℝ)*Real.exp (-2*z.re)+16*Real.exp (-(M : ℝ)*Real.exp (-2*z.re)/2) := by
  classical
  let A : Set ℕ := {i | i < m ∨ M ≤ i}
  have hSum := summable_complex_weight_square (masked_gaussian_kac_weight_summable A hx hy)
  have hLow : (∑ j ∈ range M, ‖maskedGaussianKacWeight A z j‖^2) =
      ∑ j ∈ range m, ‖(Complex.cosh z)⁻¹*Complex.tanh z^j‖^2 := by
    symm
    calc
      _ = ∑ j ∈ range m, ‖maskedGaussianKacWeight A z j‖^2 := by
        apply sum_congr rfl
        intro j hj
        have hjA : j ∈ A := Or.inl (mem_range.mp hj)
        simp only [maskedGaussianKacWeight,if_pos hjA]
      _ = _ := sum_subset (range_mono hmM) (by
        intro j hjM hjm
        have hjNot : j ∉ A := by
          change ¬(j < m ∨ M ≤ j)
          simp only [mem_range] at hjM hjm
          omega
        simp only [maskedGaussianKacWeight,if_neg hjNot,norm_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0)])
  have hHigh : (∑' j : ℕ, ‖maskedGaussianKacWeight A z (j+M)‖^2) =
      ∑' j : ℕ, ‖(Complex.cosh z)⁻¹*Complex.tanh z^(M+j)‖^2 := by
    apply tsum_congr
    intro j
    rw [Nat.add_comm j M]
    have hjA : M+j ∈ A := Or.inr (by omega)
    simp only [maskedGaussianKacWeight,if_pos hjA]
  change (∑' j : ℕ, ‖maskedGaussianKacWeight A z j‖^2) ≤ _
  rw [←hSum.sum_add_tsum_nat_add M,hLow,hHigh]
  exact add_le_add (complex_kac_kernel_low_square_mass hx hy m) (complex_kac_kernel_tail_square_mass hx hy M)

end KacSecondMomentLimitSet
