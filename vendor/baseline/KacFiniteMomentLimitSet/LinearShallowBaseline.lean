import KacFiniteMomentLimitSet.ShallowBaselineLogSum

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem shallow_baseline_log_linear_denominator_le {T α : ℝ}
    (hT : 0 ≤ T) (hα : 0 < α) (hαOne : α ≤ 1) (j : ℕ) :
    Real.log (Real.exp 1 + T / (1 + α * (j : ℝ))) ≤
      Real.log (Real.exp 1 + (T / α) / ((j : ℝ) + 1)) := by
  apply Real.log_le_log (by positivity)
  apply add_le_add le_rfl
  rw [div_div]
  exact div_le_div_of_nonneg_left hT (by positivity) (by nlinarith only [hαOne])

theorem sum_range_linear_shallow_baseline_logs_le {T α : ℝ}
    (hT : 0 ≤ T) (hα : 0 < α) (hαOne : α ≤ 1) (R : ℕ) :
    (∑ j ∈ Finset.range R, Real.log (Real.exp 1 + T / (1 + α * (j : ℝ)))) ≤
      (R : ℝ) + 4 * Real.sqrt (T / α) * Real.sqrt (R : ℝ) := by
  exact (Finset.sum_le_sum (fun j _ => shallow_baseline_log_linear_denominator_le hT hα hαOne j)).trans
    (sum_range_shallow_baseline_logs_le (div_nonneg hT hα.le) R)

theorem exists_small_linear_shallow_baseline_sum {α ε : ℝ}
    (hα : 0 < α) (hαOne : α ≤ 1) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (T : ℝ) (R : ℕ), 0 ≤ T → (R : ℝ) ≤ δ * T →
      (∑ j ∈ Finset.range R, Real.log (Real.exp 1 + T / (1 + α * (j : ℝ)))) ≤ ε * T := by
  obtain ⟨δ, hδ, hSmall⟩ := exists_small_shallow_baseline_sum (mul_pos hε hα)
  refine ⟨δ / α, div_pos hδ hα, ?_⟩
  intro T R hT hR
  have hR' : (R : ℝ) ≤ δ * (T / α) := by simpa only [div_mul_eq_mul_div, mul_div_assoc] using hR
  have hBound := hSmall (T / α) R (div_nonneg hT hα.le) hR'
  refine (Finset.sum_le_sum (fun j _ => shallow_baseline_log_linear_denominator_le hT hα hαOne j)).trans
    (hBound.trans_eq ?_)
  field_simp

end KacFiniteMomentLimitSet
