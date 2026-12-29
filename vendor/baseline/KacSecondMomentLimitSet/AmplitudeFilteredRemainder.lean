import KacSecondMomentLimitSet.AmplitudeData
import KacSecondMomentLimitSet.KernelRemainderEnvelope
import KacFiniteMomentLimitSet.AdmissibleHighKernelMean
import KacFiniteMomentLimitSet.FilteredKernelDeletion

set_option autoImplicit false

open Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem amplitude_mean_high_kernel_remainder_small {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M) :
    ∃ H : ℝ, 8 ≤ H ∧ ∀ (t a a₁ b η ε : ℝ) (h : ℕ),
      0 < t → t ≤ 1 / 8 → H ≤ (h : ℝ) →
      0 < a₁ → a ≤ a₁ → 0 < η → 0 < ε → ε ≤ η / 16 →
      8 * η ≤ b - a₁ → a₁ + η ≤ 1 / 4 →
      (Real.log (1 + 4 * b) + 1) * ε + 25 * ε ^ 2 / a₁ ≤ 1 / 8 →
      8 ≤ η * (h : ℝ) → 3 ≤ ε * (h : ℝ) →
      ∀ (ξ m α : ℕ → ℝ) (J D : Finset ℕ), (∀ i, |α i| = 1) →
        (∑ i ∈ D \ J, m i ^ 2) ≤ M ^ 2 →
        highKernelRemainderEnvelope L J t (h : ℝ) ≤ Real.exp (-(h : ℝ) / 32) →
        let E := localHighKernelFilter J (fun i => amplitudeCost L i (ξ i)) t (h : ℝ)
        let F := kacOriginJetSupport t a b (h : ℝ)
        (E.card : ℝ) * Real.log (Real.exp 1 + (h : ℝ)) ≤ ε * (h : ℝ) →
        ∀ (j : Fin ⌊η * (h : ℝ)⌋₊) (z : ℂ), 7 * t / 8 ≤ z.re →
          ‖(∑ i ∈ D \ J, (α i * m i) • filteredHighDerivativeKernel E F
              t h (⌈a₁ * (h : ℝ)⌉₊ + j.val) i z) +
            (∑ i ∈ J, (α i * ξ i) • filteredHighDerivativeKernel E F
              t h (⌈a₁ * (h : ℝ)⌉₊ + j.val) i z)‖ ≤
                2 * Real.exp (-(h : ℝ) / 32) := by
  obtain ⟨H, hH, hMean⟩ := admissible_high_kernel_mean_small hM
  refine ⟨H, hH, ?_⟩
  intro t a a₁ b η ε h ht htSmall hLarge ha₁ ha hη hε hεη hGap hSmall hKernel hDim hεLarge
    ξ m α J D hα hMeanSq hEnvelope
  dsimp only
  let E := localHighKernelFilter J (fun i => amplitudeCost L i (ξ i)) t (h : ℝ)
  let F := kacOriginJetSupport t a b (h : ℝ)
  intro hLoss j z hz
  have hh : 8 ≤ h := by exact_mod_cast (hH.trans hLarge)
  have hBud := admissible_selected_high_kernel_budgets ht htSmall ha₁ ha hη hε hεη hGap hSmall
    hKernel hh hDim hεLarge E hLoss j
  have hAmp (i : ℕ) (_hi : i ∈ J) : |α i * ξ i| ≤
      L * Real.sqrt ((i : ℝ) + 1) * Real.exp (amplitudeCost L i (ξ i)) := by
    rw [abs_mul, hα i, one_mul]
    exact amplitudeCost_amplitude hL i (ξ i)
  have hRevealed := (unremoved_high_kernel_bound J (fun i => α i * ξ i)
    (fun i => amplitudeCost L i (ξ i))
    (fun i => filteredHighDerivativeKernel E F t h (⌈a₁ * (h : ℝ)⌉₊ + j.val) i z)
    hL.le (Nat.cast_nonneg h) hAmp (fun i _hi => (hBud.2 z hz).1 i)).trans hEnvelope
  have hSquare (i : ℕ) : α i ^ 2 = 1 := by rw [← sq_abs, hα i, one_pow]
  have hPhaseMean : (∑ i ∈ D \ J, (α i * m i) ^ 2) ≤ M ^ 2 := by
    simpa only [mul_pow, hSquare, one_mul] using hMeanSq
  have hMeanBound := hMean t a a₁ b η ε h ht htSmall hLarge ha₁ ha hη hε hεη hGap hSmall hKernel
    hDim hεLarge E (D \ J) hLoss (fun i => α i * m i) hPhaseMean j z hz
  rw [filtered_high_kernel_sum_remove_filter E F J t h (⌈a₁ * (h : ℝ)⌉₊ + j.val) (fun i => α i * ξ i) z]
  exact (norm_add_le _ _).trans ((add_le_add hMeanBound hRevealed).trans_eq (by ring))

end KacSecondMomentLimitSet
