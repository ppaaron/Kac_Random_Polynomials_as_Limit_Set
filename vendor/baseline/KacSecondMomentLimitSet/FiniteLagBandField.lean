import KacSecondMomentLimitSet.RealSechSections
import KacSecondMomentLimitSet.FiniteBandPrefixDifference

set_option autoImplicit false

open Polynomial Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

noncomputable def lagBandComplexField (a : ℕ → ℝ) (m N : ℕ) (z : ℂ) : ℂ :=
  (Complex.cosh z)⁻¹*(realShiftedBlockPolynomial (fun j => a (m+j)) m N).eval₂
    Complex.ofRealHom (Complex.tanh z)

theorem lag_band_complex_field_sum (a : ℕ → ℝ) (m N : ℕ) (z : ℂ) :
    lagBandComplexField a m N z = (Complex.cosh z)⁻¹*
      (∑ j ∈ range (N+1), (a (m+j) : ℂ)*Complex.tanh z^(m+j)) := by
  simp only [lagBandComplexField,Polynomial.eval₂_eq_eval_map,realShiftedBlockPolynomial_map,
    shiftedBlockPolynomial_eval,prefixPolynomial_eval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_add]
  ring

theorem lag_band_complex_field_sub (a b : ℕ → ℝ) (m N : ℕ) (z : ℂ) :
    lagBandComplexField a m N z-lagBandComplexField b m N z =
      lagBandComplexField (fun j => a j-b j) m N z := by
  simp only [lag_band_complex_field_sum,Complex.ofReal_sub,sub_mul,Finset.sum_sub_distrib,mul_sub]

theorem lag_band_complex_field_analytic (a : ℕ → ℝ) (m N : ℕ) {z : ℂ}
    (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1/4) : AnalyticAt ℂ (lagBandComplexField a m N) z := by
  exact analyticAt_real_polynomial_sech_section _ hx hy

theorem lag_band_complex_field_real (a : ℕ → ℝ) (m N : ℕ) (u : ℝ) :
    lagBandComplexField a m N (u : ℂ) =
      ((Real.cosh u)⁻¹*(realShiftedBlockPolynomial (fun j => a (m+j)) m N).eval (Real.tanh u) : ℝ) := by
  exact real_polynomial_sech_section_ofReal _ u

theorem lag_band_field_difference_of_prefix {ξ g : ℕ → ℝ} {σ H : ℝ} {m N M : ℕ}
    (hH : 0 ≤ H) (hDegree : m+N+1 ≤ M)
    (hPrefix : ∀ j ≤ M, |kacSignedPrefixDifference ξ g σ j| ≤ H)
    {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1/4) :
    ‖lagBandComplexField (signedKacCoefficients σ ξ) m N z-
      lagBandComplexField (signedKacCoefficients σ g) m N z‖ ≤ 36*H*Real.exp (-z.re) := by
  rw [lag_band_complex_field_sub]
  let a (j : ℕ) : ℝ := signedKacCoefficients σ ξ (m+j)-signedKacCoefficients σ g (m+j)
  have hPref : ∀ k ≤ N, |∑ j ∈ range (k+1), a j| ≤ 2*H := by
    intro k hk
    have h := finite_band_signed_prefix_difference_bound hPrefix m (k+1) (by omega)
    convert h using 1
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simp only [a,signedKacCoefficients]
    ring
  have hDecay := shifted_block_sech_decay (l := m) (show 0 ≤ 2*H by positivity)
    (complex_prefix_bound_of_real hPref) hx hy
  change ‖(Complex.cosh z)⁻¹*(realShiftedBlockPolynomial a m N).eval₂ Complex.ofRealHom (Complex.tanh z)‖ ≤ _
  rw [Polynomial.eval₂_eq_eval_map,realShiftedBlockPolynomial_map]
  have hExp : Real.exp (-(m : ℝ)*Real.exp (-2*z.re)/4) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Real.exp_pos (-2*z.re)).le])
  exact hDecay.trans ((mul_le_mul_of_nonneg_left hExp (by positivity)).trans_eq (by ring))

end KacSecondMomentLimitSet
