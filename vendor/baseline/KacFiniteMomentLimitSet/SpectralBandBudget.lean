import Mathlib

set_option autoImplicit false

open MeasureTheory Finset Set
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem spectral_alias_integral_budget {F : ℝ → ℝ} (hF : Integrable F) (hNonneg : ∀ x, 0 ≤ F x)
    (N : ℕ) {b : ℝ} (hb : 0 < b) :
    (∑ l : Fin N, ∫ freq : ℝ in -Real.pi / b..Real.pi / b,
      F (freq + 2 * Real.pi * (l.val : ℝ) / b)) ≤ ∫ freq : ℝ, F freq := by
  let t : ℕ → ℝ := fun l => -Real.pi / b + 2 * Real.pi * (l : ℝ) / b
  have hCell (l : ℕ) :
      (∫ freq : ℝ in -Real.pi / b..Real.pi / b, F (freq + 2 * Real.pi * (l : ℝ) / b)) =
        ∫ freq : ℝ in t l..t (l + 1), F freq := by
    rw [intervalIntegral.integral_comp_add_right]
    have hRight : Real.pi / b + 2 * Real.pi * (l : ℝ) / b = t (l + 1) := by
      dsimp only [t]
      push_cast
      ring
    rw [hRight]
  rw [Fin.sum_univ_eq_sum_range (fun l : ℕ => ∫ freq : ℝ in -Real.pi / b..Real.pi / b,
    F (freq + 2 * Real.pi * (l : ℝ) / b)) N]
  simp_rw [hCell]
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hF.intervalIntegrable)]
  have hOrder : t 0 ≤ t N := by
    have h : 0 ≤ 2 * Real.pi * (N : ℝ) / b := by positivity
    dsimp only [t]
    norm_num
    linarith only [h]
  rw [intervalIntegral.integral_of_le hOrder]
  exact setIntegral_le_integral hF (ae_of_all _ hNonneg)

end KacFiniteMomentLimitSet
