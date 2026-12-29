import KacSecondMomentLimitSet.FiniteLagBandField
import KacSecondMomentLimitSet.DyadicLagBandGeometry

set_option autoImplicit false

open Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

noncomputable def lagBandIntervalField (a : ℕ → ℝ) (m M : ℕ) (z : ℂ) : ℂ :=
  (Complex.cosh z)⁻¹*∑ j ∈ Finset.Ico m M, (a j : ℂ)*Complex.tanh z^j

theorem lag_band_field_eq_interval_field (a : ℕ → ℝ) (m N : ℕ) (z : ℂ) :
    lagBandComplexField a m N z = lagBandIntervalField a m (m+N+1) z := by
  rw [lag_band_complex_field_sum]
  unfold lagBandIntervalField
  congr 1
  rw [show m+N+1 = m+(N+1) by omega,sum_Ico_eq_sub _ (Nat.le_add_right _ _),
    sum_range_add (fun j => (a j : ℂ)*Complex.tanh z^j) m (N+1)]
  ring

theorem lag_band_interval_field_add (a : ℕ → ℝ) {m M K : ℕ} (hmM : m ≤ M) (hMK : M ≤ K) (z : ℂ) :
    lagBandIntervalField a m K z = lagBandIntervalField a m M z+lagBandIntervalField a M K z := by
  simp only [lagBandIntervalField,←mul_add]
  congr 1
  exact (sum_Ico_consecutive _ hmM hMK).symm

theorem lag_band_interval_dyadic_unit (a : ℕ → ℝ) (j : ℕ) (z : ℂ) :
    lagBandIntervalField a (2^j) (2^(j+1)) z = lagBandComplexField a (2^j) (2^j-1) z := by
  rw [lag_band_field_eq_interval_field]
  have hPos : 0 < (2 : ℕ)^j := pow_pos (by norm_num) j
  have hEnd : 2^j+(2^j-1)+1 = (2 : ℕ)^(j+1) := by rw [pow_succ]; omega
  rw [hEnd]

theorem lag_band_interval_dyadic_decomposition (a : ℕ → ℝ) (k s : ℕ) (z : ℂ) :
    lagBandIntervalField a (2^k) (2^(k+s)) z =
      ∑ r ∈ range s, lagBandComplexField a (2^(k+r)) (2^(k+r)-1) z := by
  induction s with
  | zero => simp only [Nat.add_zero,lagBandIntervalField,Finset.Ico_self,sum_empty,mul_zero,range_zero]
  | succ s ih =>
    rw [sum_range_succ]
    have hLow : (2 : ℕ)^k ≤ 2^(k+s) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hHigh : (2 : ℕ)^(k+s) ≤ 2^(k+s+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [show k+(s+1) = k+s+1 by omega,lag_band_interval_field_add a hLow hHigh z,
      lag_band_interval_dyadic_unit,ih]

theorem dyadic_lag_band_unit_decomposition (a : ℕ → ℝ) {s : ℕ} (hs : 1 ≤ s) (k : ℕ) (z : ℂ) :
    lagBandComplexField a (2^k) (dyadicLagBandLength k s) z =
      ∑ r ∈ range s, lagBandComplexField a (2^(k+r)) (2^(k+r)-1) z := by
  rw [lag_band_field_eq_interval_field,dyadic_lag_band_degree hs,lag_band_interval_dyadic_decomposition]

end KacSecondMomentLimitSet
