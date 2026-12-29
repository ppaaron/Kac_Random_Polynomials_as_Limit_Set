import KacFiniteMomentLimitSet.ComplexGridBudget

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem eventually_single_cell_jensen_budget {ell : ℝ} (hell : 0 < ell) :
    ∀ᶠ h : ℕ in atTop,
      Real.log (2 * (1 + (h : ℝ) ^ 2) / Real.exp (-(ell / 4) * (h : ℝ))) / ell < (h : ℝ) := by
  have hExp := eventually_stretched_exp_linear_lower (κ := 1) (L := ell / 4)
    (by norm_num) (by positivity) 2
  simp only [Real.rpow_one] at hExp
  filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun h : ℕ => (h : ℝ)) atTop atTop).eventually hExp,
    eventually_ge_atTop (1 : ℕ)] with h hExp hh
  have hH : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  have hPos : 0 < (h : ℝ) := zero_lt_one.trans_le hH
  have hNumerator : 0 < 2 * (1 + (h : ℝ) ^ 2) := by positivity
  have hSquare := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (h : ℝ)) hExp 2
  have hExpSquare : Real.exp (ell / 4 * (h : ℝ)) ^ 2 = Real.exp ((ell / 2) * (h : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hExpSquare] at hSquare
  have hNum : 2 * (1 + (h : ℝ) ^ 2) ≤ Real.exp ((ell / 2) * (h : ℝ)) := by
    have h := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1) hH
    nlinarith only [hSquare, h]
  have hLog : Real.log (2 * (1 + (h : ℝ) ^ 2)) ≤ (ell / 2) * (h : ℝ) :=
    (Real.log_le_iff_le_exp hNumerator).mpr hNum
  rw [Real.log_div hNumerator.ne' (Real.exp_ne_zero _), Real.log_exp]
  apply (div_lt_iff₀ hell).mpr
  nlinarith only [hLog, mul_pos hell hPos]

end KacFiniteMomentLimitSet
