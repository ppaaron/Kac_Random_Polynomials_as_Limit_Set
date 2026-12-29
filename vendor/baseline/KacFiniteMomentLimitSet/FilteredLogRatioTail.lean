import KacFiniteMomentLimitSet.FilteredLogRatioMoment
import KacFiniteMomentLimitSet.CountLogMomentBudget

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611 Finset Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem filteredGaussian_grid_log_ratio_tail (k : ℕ) {κ C M b : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hC : 0 < C) (hM : 0 ≤ M) (hb : 0 < b) (hb₁ : b ≤ 1) (D : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ m : ℕ, 0 < m → (m : ℝ) ≤ C * (1 + T ^ κ) →
      ∀ P : Fin m → ℝ[X], (∀ i, P i ≠ 0) → (∀ i, (P i).natDegree ≤ k) →
      ∀ u₀ : ℝ, 2 ≤ u₀ → ∀ f : Fin m → (ℕ → ℝ) → ℝ, (∀ i sample, 0 ≤ f i sample) →
      (∀ i, ∀ n : ℕ, Integrable (fun sample => f i sample ^ n) gaussianCoefficientMeasure ∧
        (∫ sample, f i sample ^ n ∂gaussianCoefficientMeasure) ≤ M * (4 : ℝ) ^ n * (n.factorial : ℝ)) →
      gaussianCoefficientMeasure.real {sample | 8 * (D + 1) * T ≤
        ∑ i : Fin m, Real.log (2 * (1 + f i sample) /
          |filteredGaussianProcess (P i) (u₀ + b * (i.val : ℝ)) sample|)} ≤ Real.exp (-D * T) := by
  obtain ⟨K, hK, hLog⟩ := filteredGaussian_grid_log_ratio_moment k hb hb₁
  filter_upwards [eventually_count_log_moment_budget hκ hκ₁ hC hK hM (by norm_num : (0 : ℝ) < 1)] with T hBudget
  intro m hm hmBound P hP hDegree u₀ hu₀ f hf hMoment
  have h := hLog m hm P hP hDegree u₀ hu₀ f hf M hMoment
  let L (sample : ℕ → ℝ) : ℝ := ∑ i : Fin m, Real.log (2 * (1 + f i sample) /
    |filteredGaussianProcess (P i) (u₀ + b * (i.val : ℝ)) sample|)
  have hFunction : (fun sample => Real.exp ((1 / 8 : ℝ) * L sample)) =
      (fun sample => Real.exp ((∑ i : Fin m, Real.log (2 * (1 + f i sample) /
        |filteredGaussianProcess (P i) (u₀ + b * (i.val : ℝ)) sample|)) / 8)) := by
    funext sample
    congr 1
    dsimp only [L]
    ring
  have hMGFInt : Integrable (fun sample => Real.exp ((1 / 8 : ℝ) * L sample)) gaussianCoefficientMeasure := by
    rw [hFunction]
    exact h.1
  have hMGF : mgf L gaussianCoefficientMeasure (1 / 8 : ℝ) ≤ Real.exp T := by
    unfold mgf
    rw [hFunction]
    exact h.2.trans (by simpa only [one_mul] using hBudget m hmBound)
  have hTail := measure_ge_le_exp_mul_mgf (X := L) (8 * (D + 1) * T)
    (by norm_num : (0 : ℝ) ≤ 1 / 8) hMGFInt
  change gaussianCoefficientMeasure.real {sample | 8 * (D + 1) * T ≤ L sample} ≤ _
  calc
    _ ≤ Real.exp (-(1 / 8 : ℝ) * (8 * (D + 1) * T)) * mgf L gaussianCoefficientMeasure (1 / 8 : ℝ) := hTail
    _ ≤ Real.exp (-(1 / 8 : ℝ) * (8 * (D + 1) * T)) * Real.exp T :=
      mul_le_mul_of_nonneg_left hMGF (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end KacFiniteMomentLimitSet
