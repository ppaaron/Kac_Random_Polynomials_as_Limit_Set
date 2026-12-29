import KacFiniteMomentLimitSet.AdmissibleSelectedKernelBudgets
import KacFiniteMomentLimitSet.OutlierAmplitude
import KacFiniteMomentLimitSet.KernelLogCoordinates
import KacFiniteMomentLimitSet.RevealedKernelBudgetAbsorption

set_option autoImplicit false

open KacLimitSet2611 Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def localHighKernelFilter (J : Finset ℕ) (cost : ℕ → ℝ) (t h : ℝ) : Finset ℕ := by
  classical
  exact J.filter (fun i => (h / 8) * (1 + |Real.log (t * ((i : ℝ) + 1) / h)|) ≤ cost i)

theorem localHighKernelFilter_unremoved (J : Finset ℕ) (cost : ℕ → ℝ) (t h : ℝ)
    {i : ℕ} (hi : i ∈ J \ localHighKernelFilter J cost t h) :
    cost i ≤ (h / 8) * (1 + |Real.log (t * ((i : ℝ) + 1) / h)|) := by
  classical
  have hiJ := (Finset.mem_sdiff.mp hi).1
  have hiE := (Finset.mem_sdiff.mp hi).2
  apply (lt_of_not_ge _).le
  intro h
  exact hiE (Finset.mem_filter.mpr ⟨hiJ, h⟩)

set_option maxHeartbeats 1800000 in
theorem finite_row_unremoved_high_kernel_small {L B : ℝ} (hL : 0 < L) (hB : 0 ≤ B) :
    ∃ H A : ℝ, 8 ≤ H ∧ 0 < A ∧
      ∀ (t T a a₁ b η ε : ℝ) (h : ℕ),
        0 < t → t ≤ 1 / 8 → 0 ≤ T → H ≤ (h : ℝ) →
        A * Real.log (Real.exp 1 + T / (1 + Real.log ((h : ℝ) / t))) ≤ (h : ℝ) →
        0 < a₁ → a ≤ a₁ → 0 < η → 0 < ε → ε ≤ η / 16 → 8 * η ≤ b - a₁ → a₁ + η ≤ 1 / 4 →
        (Real.log (1 + 4 * b) + 1) * ε + 25 * ε ^ 2 / a₁ ≤ 1 / 8 →
        8 ≤ η * (h : ℝ) → 3 ≤ ε * (h : ℝ) →
        ∀ (ξ : ℕ → ℝ) (J D : Finset ℕ), J ⊆ D →
          (∀ i ∈ J, outlierThreshold L i < |ξ i|) →
          (∑ i ∈ D, logarithmicOutlierCost L i (ξ i)) ≤ B * T →
          let cost := fun i => logarithmicOutlierCost L i (ξ i)
          let E := localHighKernelFilter J cost t (h : ℝ)
          let F := kacOriginJetSupport t a b (h : ℝ)
          (E.card : ℝ) * Real.log (Real.exp 1 + (h : ℝ)) ≤ ε * (h : ℝ) →
          ∀ (j : Fin ⌊η * (h : ℝ)⌋₊) (z : ℂ), 7 * t / 8 ≤ z.re →
            ‖∑ i ∈ J \ E, ξ i • filteredHighDerivativeKernel E F t h (⌈a₁ * (h : ℝ)⌉₊ + j.val) i z‖ ≤
              Real.exp (-(h : ℝ) / 32) := by
  obtain ⟨H, A, hH, hA, hAbs⟩ := revealed_kernel_budget_absorption hL.le hB
  refine ⟨H, A, hH, hA, ?_⟩
  intro t T a a₁ b η ε h ht htSmall hT hHh hScale ha₁ ha hη hε hεη hGap hSmall hKernelLoss hDim hLarge
    ξ J D hJD hOut hW
  dsimp only
  let cost := fun i => logarithmicOutlierCost L i (ξ i)
  let E := localHighKernelFilter J cost t (h : ℝ)
  let F := kacOriginJetSupport t a b (h : ℝ)
  intro hLoss j z hz
  have hhReal : 8 ≤ (h : ℝ) := hH.trans hHh
  have hh : 8 ≤ h := by exact_mod_cast hhReal
  have hBudget := admissible_selected_high_kernel_budgets ht htSmall ha₁ ha hη hε hεη hGap hSmall
    hKernelLoss hh hDim hLarge E hLoss j
  have hKernel := (hBudget.2 z hz).1
  have hRemoved := fun i (hi : i ∈ J \ E) => localHighKernelFilter_unremoved J cost t (h : ℝ) hi
  have hRem := log_localized_remainder_bound (J \ E) ξ
    (fun i => filteredHighDerivativeKernel E F t h (⌈a₁ * (h : ℝ)⌉₊ + j.val) i z) cost
    hL.le hhReal ht (htSmall.trans (by norm_num))
    (fun i _ => logarithmicOutlierCost_amplitude hL i (ξ i))
    (fun i _ => hKernel i) hRemoved
  have hSub : J \ E ⊆ D := fun i hi => hJD (Finset.mem_sdiff.mp hi).1
  have hWWeight := (finite_outlier_weight_sum_le_budget hL ξ (J \ E) D hSub
    (fun i hi => hOut i (Finset.mem_sdiff.mp hi).1)).trans hW
  have hCenter : 0 ≤ Real.log ((h : ℝ) / t) :=
    Real.log_nonneg ((one_le_div ht).mpr (by linarith only [hhReal, htSmall]))
  simpa only [neg_div] using hAbs T (Real.log ((h : ℝ) / t)) (h : ℝ) _ _ hT hCenter hHh hScale hWWeight hRem

end KacFiniteMomentLimitSet
