import KacFiniteMomentLimitSet.ShortCellSamplingScales

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem short_cell_sampling_factor_bound {B L : ℝ} (hB : 0 ≤ B) (hL : 0 < L)
    (s : ℕ) (hs : 1 ≤ s) (h : ℝ) :
    Real.exp (B * (s : ℝ) * ((s : ℝ) + 1) / L) * (4 * Real.exp (-h)) ^ s ≤
      Real.exp (-(s : ℝ) * h + (2 * B / L + Real.log 4) * (s : ℝ) ^ 2) := by
  have hs₁ : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hLog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hPower : (4 * Real.exp (-h)) ^ s = Real.exp ((s : ℝ) * (Real.log 4 - h)) := by
    rw [show 4 * Real.exp (-h) = Real.exp (Real.log 4 - h) from by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4)]]
    exact (Real.exp_nat_mul (Real.log 4 - h) s).symm
  rw [hPower, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hSquare : (s : ℝ) * ((s : ℝ) + 1) ≤ 2 * (s : ℝ) ^ 2 := by nlinarith only [hs₁]
  have hLinear : (s : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith only [hs₁]
  have hA := mul_le_mul_of_nonneg_left hSquare (div_nonneg hB hL.le)
  have hD := mul_le_mul_of_nonneg_left hLinear hLog
  linear_combination hA + hD

theorem eventually_short_cell_sampling_exponential {κ c₀ D B L : ℝ}
    (hκ : 1 / 2 < κ) (hκ₁ : κ < 1) (hc₀ : 0 < c₀)
    (hB : 0 < B) (hL : 0 < L) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ T : ℝ in atTop,
      let s := shortCellSampleNumber A κ T
      Real.exp (B * (s : ℝ) * ((s : ℝ) + 1) / L) *
        (4 * Real.exp (-c₀ * T ^ κ)) ^ s ≤ Real.exp (-(D + 2) * T) := by
  let A : ℝ := max 1 ((D + 3) / c₀)
  have hA₁ : 1 ≤ A := le_max_left _ _
  have hA : 0 < A := zero_lt_one.trans_le hA₁
  have hChoice : D + 3 ≤ c₀ * A := by
    have h := (div_le_iff₀ hc₀).mp (le_max_right 1 ((D + 3) / c₀))
    simpa only [mul_comm] using h
  let C : ℝ := 2 * B / L + Real.log 4
  have hC : 0 ≤ C := add_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  refine ⟨A, hA₁, ?_⟩
  filter_upwards [eventually_shortCellSampleNumber_square_budget hA hκ hκ₁ (by norm_num : (0 : ℝ) < 1) hC,
    eventually_ge_atTop (1 : ℝ)] with T hBudget hT
  let s := shortCellSampleNumber A κ T
  have hs : 1 ≤ s := (shortCellSampleNumber_bounds hA hκ₁.le hT).1
  have hMain : (D + 3) * T ≤ c₀ * (s : ℝ) * T ^ κ := by
    have h₁ := mul_le_mul_of_nonneg_right hChoice (zero_le_one.trans hT)
    have h₂ := mul_le_mul_of_nonneg_left (shortCellSampleNumber_power_lower hA hκ₁.le hT) hc₀.le
    nlinarith only [h₁, h₂]
  have hFactor := short_cell_sampling_factor_bound hB.le hL s hs (c₀ * T ^ κ)
  have hExp : -(s : ℝ) * (c₀ * T ^ κ) + C * (s : ℝ) ^ 2 ≤ -(D + 2) * T := by
    change C * (s : ℝ) ^ 2 ≤ 1 * T at hBudget
    nlinarith only [hMain, hBudget]
  simpa only [neg_mul] using hFactor.trans (Real.exp_le_exp.mpr hExp)

end KacFiniteMomentLimitSet
