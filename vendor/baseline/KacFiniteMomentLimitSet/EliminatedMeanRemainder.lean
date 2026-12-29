import KacFiniteMomentLimitSet.AdmissibleHighKernelMean
import KacFiniteMomentLimitSet.EliminatedHoleWeights

set_option autoImplicit false

open Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem eliminated_high_kernel_revealed_sum
    (E F J : Finset ℕ) (hJE : J ⊆ E) (t : ℝ) (h q : ℕ) (a : ℕ → ℝ) (z : ℂ) :
    (∑ i ∈ J, a i • filteredHighDerivativeKernel E F t h q i z) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [filteredHighDerivativeKernel_vanishes (hJE hi)]
  simp

theorem eliminated_mean_high_kernel_remainder_small {M : ℝ} (hM : 0 ≤ M) :
    ∃ H : ℝ, 8 ≤ H ∧ ∀ (t a a₁ b η ε : ℝ) (h : ℕ),
      0 < t → t ≤ 1 / 8 → H ≤ (h : ℝ) →
      0 < a₁ → a ≤ a₁ → 0 < η → 0 < ε → ε ≤ η / 16 →
      8 * η ≤ b - a₁ → a₁ + η ≤ 1 / 4 →
      (Real.log (1 + 4 * b) + 1) * ε + 25 * ε ^ 2 / a₁ ≤ 1 / 8 →
      8 ≤ η * (h : ℝ) → 3 ≤ ε * (h : ℝ) →
      ∀ (E J D : Finset ℕ), J ⊆ E →
      (E.card : ℝ) * Real.log (Real.exp 1 + (h : ℝ)) ≤ ε * (h : ℝ) →
      ∀ (m α ξ : ℕ → ℝ), (∀ i, |α i| = 1) →
      (∑ i ∈ D \ J, m i ^ 2) ≤ M ^ 2 →
      ∀ (j : Fin ⌊η * (h : ℝ)⌋₊) (z : ℂ), 7 * t / 8 ≤ z.re →
        ‖(∑ i ∈ D \ J, (α i * m i) • filteredHighDerivativeKernel E (kacOriginJetSupport t a b (h : ℝ))
          t h (⌈a₁ * (h : ℝ)⌉₊ + j.val) i z) +
          (∑ i ∈ J, (α i * ξ i) • filteredHighDerivativeKernel E (kacOriginJetSupport t a b (h : ℝ))
            t h (⌈a₁ * (h : ℝ)⌉₊ + j.val) i z)‖ ≤ 2 * Real.exp (-(h : ℝ) / 32) := by
  obtain ⟨H, hH, hMean⟩ := admissible_high_kernel_mean_small hM
  refine ⟨H, hH, ?_⟩
  intro t a a₁ b η ε h ht htSmall hLarge ha₁ ha hη hε hεη hGap hSmall hKernel hDim hεLarge
    E J D hJE hLoss m α ξ hα hMeanSq j z hz
  have hSquare (i : ℕ) : α i ^ 2 = 1 := by rw [← sq_abs, hα, one_pow]
  have hPhaseMean : (∑ i ∈ D \ J, (α i * m i) ^ 2) ≤ M ^ 2 := by
    simpa only [mul_pow, hSquare, one_mul] using hMeanSq
  have hBound := hMean t a a₁ b η ε h ht htSmall hLarge ha₁ ha hη hε hεη hGap hSmall hKernel
    hDim hεLarge E (D \ J) hLoss (fun i => α i * m i) hPhaseMean j z hz
  rw [eliminated_high_kernel_revealed_sum E _ J hJE, add_zero]
  exact hBound.trans (by have h := Real.exp_pos (-(h : ℝ) / 32); linarith only [h])

end KacFiniteMomentLimitSet
