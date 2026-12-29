import KacSecondMomentLimitSet.GuardedGaussianSquareMass

set_option autoImplicit false

open Finset KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem outside_kernel_finite_square_mass (J : Finset ℕ) {m M : ℕ}
    (hJ : ∀ j ∈ J, j < m ∨ M ≤ j) {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1/4)
    (hm : 0 < m) (hmM : m ≤ M) {R : ℝ} (hR : 0 ≤ R)
    (hLeft : (1/2)*Real.log (m : ℝ)+R ≤ z.re)
    (hRight : z.re ≤ (1/2)*Real.log (M : ℝ)-R) :
    (∑ j ∈ J, ‖(Complex.cosh z)⁻¹*Complex.tanh z^j‖^2) ≤ 20*Real.exp (-2*R) := by
  classical
  let A : Set ℕ := {i | i < m ∨ M ≤ i}
  have hSum := summable_complex_weight_square (masked_gaussian_kac_weight_summable A hx hy)
  have hFinite : (∑ j ∈ J, ‖(Complex.cosh z)⁻¹*Complex.tanh z^j‖^2) =
      ∑ j ∈ J, ‖maskedGaussianKacWeight A z j‖^2 := by
    apply sum_congr rfl
    intro j hj
    simp only [maskedGaussianKacWeight,if_pos (show j ∈ A from hJ j hj)]
  rw [hFinite]
  exact (hSum.sum_le_tsum J (fun j _ => sq_nonneg _)).trans
    (guarded_gaussian_outside_square_mass hx hy hm hmM hR hLeft hRight)

end KacSecondMomentLimitSet
