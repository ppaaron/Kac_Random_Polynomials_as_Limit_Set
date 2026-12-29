import KacSecondMomentLimitSet.MaskedGaussianSquareMass
import KacSecondMomentLimitSet.ExponentialGuardVariance

set_option autoImplicit false

namespace KacSecondMomentLimitSet

theorem guarded_gaussian_outside_square_mass {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1/4)
    {m M : ℕ} (hm : 0 < m) (hmM : m ≤ M) {R : ℝ} (hR : 0 ≤ R)
    (hLeft : (1/2)*Real.log (m : ℝ)+R ≤ z.re)
    (hRight : z.re ≤ (1/2)*Real.log (M : ℝ)-R) :
    (∑' j : ℕ, ‖maskedGaussianKacWeight {i | i < m ∨ M ≤ i} z j‖^2) ≤ 20*Real.exp (-2*R) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr (hm.trans_le hmM)
  have hLow := mul_le_mul_of_nonneg_left (low_logarithmic_guard hmR hLeft) (show (0 : ℝ) ≤ 4 by norm_num)
  have hHigh := mul_le_mul_of_nonneg_left (high_guard_exponential hMR hR hRight) (show (0 : ℝ) ≤ 16 by norm_num)
  have hSum := masked_gaussian_outside_square_mass hx hy hmM
  nlinarith only [hLow,hHigh,hSum]

theorem guarded_gaussian_outside_variance_scale {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1/4)
    {m M : ℕ} (hm : 0 < m) (hmM : m ≤ M) {R : ℝ} (hR : 0 ≤ R)
    (hLeft : (1/2)*Real.log (m : ℝ)+R ≤ z.re)
    (hRight : z.re ≤ (1/2)*Real.log (M : ℝ)-R) :
    (∑' j : ℕ, ‖maskedGaussianKacWeight {i | i < m ∨ M ≤ i} z j‖^2) ≤ (8*Real.exp (-R))^2 := by
  have hScale : (8*Real.exp (-R))^2 = 64*Real.exp (-2*R) := by
    rw [mul_pow,←Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    congr 1
    congr 1
    ring
  rw [hScale]
  exact (guarded_gaussian_outside_square_mass hx hy hm hmM hR hLeft hRight).trans
    (by nlinarith [Real.exp_pos (-2*R)])

end KacSecondMomentLimitSet
