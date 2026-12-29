import KacFiniteMomentLimitSet.AdmissibleSelectedKernelBudgets
import KacFiniteMomentLimitSet.FilteredHighMeanBudget

set_option autoImplicit false

open Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem admissible_high_kernel_mean_small {M : ℝ} (hM : 0 ≤ M) :
    ∃ H : ℝ, 8 ≤ H ∧ ∀ (t a a₁ b η ε : ℝ) (h : ℕ),
      0 < t → t ≤ 1 / 8 → H ≤ (h : ℝ) →
      0 < a₁ → a ≤ a₁ → 0 < η → 0 < ε → ε ≤ η / 16 →
      8 * η ≤ b - a₁ → a₁ + η ≤ 1 / 4 →
      (Real.log (1 + 4 * b) + 1) * ε + 25 * ε ^ 2 / a₁ ≤ 1 / 8 →
      8 ≤ η * (h : ℝ) → 3 ≤ ε * (h : ℝ) →
      ∀ E D : Finset ℕ,
      (E.card : ℝ) * Real.log (Real.exp 1 + (h : ℝ)) ≤ ε * (h : ℝ) →
      ∀ m : ℕ → ℝ, (∑ i ∈ D, m i ^ 2) ≤ M ^ 2 →
      ∀ (j : Fin ⌊η * (h : ℝ)⌋₊) (z : ℂ), 7 * t / 8 ≤ z.re →
      ‖∑ i ∈ D, m i • filteredHighDerivativeKernel E (kacOriginJetSupport t a b (h : ℝ))
        t h (⌈a₁ * (h : ℝ)⌉₊ + j.val) i z‖ ≤ Real.exp (-(h : ℝ) / 32) := by
  obtain ⟨H, hH, hSmall⟩ := eventually_high_kernel_mean_scale_small hM
  refine ⟨max 8 H, le_max_left _ _, ?_⟩
  intro t a a₁ b η ε h ht htSmall hLarge ha₁ ha hη hε hεη hGap hSmallDim hKernel hDim hεLarge E D hLoss m hm j z hz
  have hh : 8 ≤ h := by exact_mod_cast (show (8 : ℝ) ≤ (h : ℝ) from (le_max_left _ _).trans hLarge)
  have hBudget := admissible_selected_high_kernel_budgets ht htSmall ha₁ ha hη hε hεη hGap
    hSmallDim hKernel hh hDim hεLarge E hLoss j
  have hNorm := norm_finset_sum_smul_le_of_square_budgets D m
    (fun i => filteredHighDerivativeKernel E (kacOriginJetSupport t a b (h : ℝ))
      t h (⌈a₁ * (h : ℝ)⌉₊ + j.val) i z) hM (by positivity) hm ((hBudget.2 z hz).2 D)
  exact hNorm.trans (hSmall h ((le_max_right _ _).trans hLarge))

end KacFiniteMomentLimitSet
