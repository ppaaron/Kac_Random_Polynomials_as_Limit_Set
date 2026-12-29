import Mathlib

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem geometric_square_mass (s q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    (∑' j : ℕ, (s*q^j)^2) = s^2/(1-q^2) := by
  have hqSq : q^2 < 1 := by nlinarith
  have hTerm (j : ℕ) : (s*q^j)^2 = s^2*(q^2)^j := by ring
  simp only [hTerm,tsum_mul_left,tsum_geometric_of_lt_one (sq_nonneg q) hqSq,div_eq_mul_inv]

theorem geometric_square_mass_le {s q a C : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (ha : 0 < a) (hGap : a ≤ 1-q) (hC : 0 ≤ C) (hScale : s^2 ≤ C*a) :
    (∑' j : ℕ, (s*q^j)^2) ≤ C := by
  rw [geometric_square_mass s q hq₀ hq₁]
  have hDenom : 0 < 1-q^2 := by nlinarith
  apply (div_le_iff₀ hDenom).mpr
  have hGapSq : a ≤ 1-q^2 := by nlinarith only [hGap,mul_nonneg hq₀ (sub_nonneg.mpr hq₁.le)]
  exact hScale.trans (mul_le_mul_of_nonneg_left hGapSq hC)

theorem geometric_square_low_mass_le (s q : ℝ) (m : ℕ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    (∑ j ∈ range m, (s*q^j)^2) ≤ (m : ℝ)*s^2 := by
  calc
    _ ≤ ∑ _j ∈ range m, s^2 := by
      apply Finset.sum_le_sum
      intro j hj
      rw [mul_pow]
      have hPow := pow_le_one₀ hq₀ hq₁ (n := j)
      have hSq : (q^j)^2 ≤ 1 := pow_le_one₀ (pow_nonneg hq₀ _) hPow
      exact (mul_le_mul_of_nonneg_left hSq (sq_nonneg s)).trans_eq (mul_one _)
    _ = _ := by simp

theorem geometric_square_tail_mass (s q : ℝ) (m : ℕ) (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    (∑' j : ℕ, (s*q^(m+j))^2) = (q^m)^2*(∑' j : ℕ, (s*q^j)^2) := by
  have hTerm (j : ℕ) : (s*q^(m+j))^2 = (q^m)^2*(s*q^j)^2 := by rw [pow_add]; ring
  simp only [hTerm,tsum_mul_left]

end KacSecondMomentLimitSet
