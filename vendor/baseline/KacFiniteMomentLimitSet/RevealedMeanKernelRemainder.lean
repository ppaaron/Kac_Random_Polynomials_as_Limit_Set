import KacFiniteMomentLimitSet.AdmissibleRevealedRemainder
import KacFiniteMomentLimitSet.AdmissibleHighKernelMean
import KacFiniteMomentLimitSet.FilteredKernelDeletion
import KacFiniteMomentLimitSet.PhaseOutlierCost

set_option autoImplicit false

open Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 2400000 in
theorem revealed_mean_high_kernel_remainder_small {L B M : ℝ}
    (hL : 0 < L) (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∃ H A : ℝ, 8 ≤ H ∧ 0 < A ∧ ∀ (t T a a₁ b η ε : ℝ) (h : ℕ),
      0 < t → t ≤ 1 / 8 → 0 ≤ T → H ≤ (h : ℝ) →
      A * Real.log (Real.exp 1 + T / (1 + Real.log ((h : ℝ) / t))) ≤ (h : ℝ) →
      0 < a₁ → a ≤ a₁ → 0 < η → 0 < ε → ε ≤ η / 16 → 8 * η ≤ b - a₁ → a₁ + η ≤ 1 / 4 →
      (Real.log (1 + 4 * b) + 1) * ε + 25 * ε ^ 2 / a₁ ≤ 1 / 8 →
      8 ≤ η * (h : ℝ) → 3 ≤ ε * (h : ℝ) →
      ∀ (ξ m α : ℕ → ℝ) (J D : Finset ℕ), J ⊆ D → (∀ i, |α i| = 1) →
        (∀ i ∈ J, outlierThreshold L i < |ξ i|) →
        (∑ i ∈ D, logarithmicOutlierCost L i (ξ i)) ≤ B * T →
        (∑ i ∈ D \ J, m i ^ 2) ≤ M ^ 2 →
        let cost := fun i => logarithmicOutlierCost L i (ξ i)
        let E := localHighKernelFilter J cost t (h : ℝ)
        let F := kacOriginJetSupport t a b (h : ℝ)
        (E.card : ℝ) * Real.log (Real.exp 1 + (h : ℝ)) ≤ ε * (h : ℝ) →
        ∀ (j : Fin ⌊η * (h : ℝ)⌋₊) (z : ℂ), 7 * t / 8 ≤ z.re →
          ‖(∑ i ∈ D \ J, (α i * m i) • filteredHighDerivativeKernel E F t h (⌈a₁ * (h : ℝ)⌉₊ + j.val) i z) +
            (∑ i ∈ J, (α i * ξ i) • filteredHighDerivativeKernel E F t h (⌈a₁ * (h : ℝ)⌉₊ + j.val) i z)‖ ≤
              2 * Real.exp (-(h : ℝ) / 32) := by
  obtain ⟨Hr, A, hHr, hA, hRevealed⟩ := finite_row_unremoved_high_kernel_small hL hB
  obtain ⟨Hm, hHm, hMean⟩ := admissible_high_kernel_mean_small hM
  refine ⟨max Hr Hm, A, hHr.trans (le_max_left _ _), hA, ?_⟩
  intro t T a a₁ b η ε h ht htSmall hT hLarge hBase ha₁ ha hη hε hεη hGap hSmall hKernel hDim hεLarge
    ξ m α J D hJD hα hOut hW hMeanSq
  dsimp only
  let E := localHighKernelFilter J (fun i => logarithmicOutlierCost L i (ξ i)) t (h : ℝ)
  let F := kacOriginJetSupport t a b (h : ℝ)
  intro hLoss j z hz
  have hCost (i : ℕ) : logarithmicOutlierCost L i (α i * ξ i) = logarithmicOutlierCost L i (ξ i) :=
    logarithmicOutlierCost_unit_phase (hα i) L i (ξ i)
  have hPhaseOut (i : ℕ) (hi : i ∈ J) : outlierThreshold L i < |α i * ξ i| := by
    simpa only [abs_mul, hα, one_mul] using hOut i hi
  have hPhaseW : (∑ i ∈ D, logarithmicOutlierCost L i (α i * ξ i)) ≤ B * T := by
    simpa only [hCost] using hW
  have hR := hRevealed t T a a₁ b η ε h ht htSmall hT ((le_max_left _ _).trans hLarge) hBase
    ha₁ ha hη hε hεη hGap hSmall hKernel hDim hεLarge (fun i => α i * ξ i) J D hJD hPhaseOut hPhaseW
  dsimp only at hR
  simp only [hCost] at hR
  have hR' := hR hLoss j z hz
  have hSquare (i : ℕ) : α i ^ 2 = 1 := by rw [← sq_abs, hα, one_pow]
  have hPhaseMean : (∑ i ∈ D \ J, (α i * m i) ^ 2) ≤ M ^ 2 := by
    simpa only [mul_pow, hSquare, one_mul] using hMeanSq
  have hM' := hMean t a a₁ b η ε h ht htSmall ((le_max_right _ _).trans hLarge)
    ha₁ ha hη hε hεη hGap hSmall hKernel hDim hεLarge E (D \ J) hLoss (fun i => α i * m i) hPhaseMean j z hz
  rw [filtered_high_kernel_sum_remove_filter E F J t h (⌈a₁ * (h : ℝ)⌉₊ + j.val) (fun i => α i * ξ i) z]
  exact (norm_add_le _ _).trans ((add_le_add hM' hR').trans_eq (by ring))

end KacFiniteMomentLimitSet
