import Mathlib

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem real_power_difference_lower {a b c : ℝ} (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b)
    (hba : b ≤ a) (q : ℕ) :
    (q : ℝ) * c ^ (q - 1) * (a - b) ≤ a ^ q - b ^ q := by
  have hTerms (i : ℕ) (hi : i ∈ range q) : c ^ (q - 1) ≤ a ^ i * b ^ (q - 1 - i) := by
    have hiq : i ≤ q - 1 := by have hh := mem_range.mp hi; omega
    calc
      _ = c ^ i * c ^ (q - 1 - i) := by rw [← pow_add, Nat.add_sub_of_le hiq]
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hc hca i) (pow_le_pow_left₀ hc hcb _)
        (pow_nonneg hc _) (pow_nonneg (hc.trans hca) _)
  have hSum : (q : ℝ) * c ^ (q - 1) ≤ ∑ i ∈ range q, a ^ i * b ^ (q - 1 - i) := by
    simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum hTerms
  have hh := mul_le_mul_of_nonneg_right hSum (sub_nonneg.mpr hba)
  rwa [geom_sum₂_mul] at hh

theorem real_abs_power_difference_lower {a b c : ℝ} (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b)
    (q : ℕ) :
    (q : ℝ) * c ^ (q - 1) * |a - b| ≤ |a ^ q - b ^ q| := by
  rcases le_total b a with hba | hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hba),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hc.trans hcb) hba q))]
    exact real_power_difference_lower hc hca hcb hba q
  · rw [abs_sub_comm a b, abs_sub_comm (a ^ q) (b ^ q), abs_of_nonneg (sub_nonneg.mpr hab),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hc.trans hca) hab q))]
    exact real_power_difference_lower hc hcb hca hab q

theorem endpoint_base_power_lower {d e : ℕ} (hd : 2 ≤ d) {m c : ℝ}
    (hm : 2 ≤ m) (hc : 0 ≤ c) (hcUpper : c ≤ 8 / 5) (hBudget : (e : ℝ) * d ≤ m) :
    0 ≤ 1 - c / m ∧ 1 - c / m ≤ 1 ∧ (1 / 5 : ℝ) ≤ (1 - c / m) ^ e := by
  have hmPos : 0 < m := by linarith only [hm]
  have hdReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hRatio : c / m ≤ 4 / 5 := (div_le_iff₀ hmPos).mpr (by linarith only [hcUpper, hm])
  have hRatioNonneg : 0 ≤ c / m := div_nonneg hc hmPos.le
  have hExp : 2 * (e : ℝ) ≤ m := by
    have hh := mul_le_mul_of_nonneg_left hdReal (Nat.cast_nonneg e : (0 : ℝ) ≤ e)
    nlinarith only [hh, hBudget]
  have hProduct : (e : ℝ) * c ≤ (4 / 5) * m := by
    have hh := mul_le_mul_of_nonneg_left hcUpper (Nat.cast_nonneg e : (0 : ℝ) ≤ e)
    nlinarith only [hh, hExp]
  have hProductRatio : (e : ℝ) * (c / m) ≤ 4 / 5 := by
    have hh := (div_le_iff₀ hmPos).mpr hProduct
    simpa only [mul_div_assoc] using hh
  have hBernoulli := one_add_mul_le_pow (a := -(c / m)) (by linarith only [hRatio] : -2 ≤ -(c / m)) e
  rw [← sub_eq_add_neg] at hBernoulli
  exact ⟨by linarith only [hRatio], by linarith only [hRatioNonneg], by nlinarith only [hBernoulli, hProductRatio]⟩

end KacSecondMomentLimitSet
