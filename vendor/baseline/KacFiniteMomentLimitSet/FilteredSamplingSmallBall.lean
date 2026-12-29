import KacFiniteMomentLimitSet.FilteredSamplingDensity
import KacFiniteMomentLimitSet.SamplingExponentialFactor
import KacLimitSet2611.GaussianShortCellTail

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem filteredGaussian_grid_small_box_exponential (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, ∀ P : Fin N → ℝ[X],
      (∀ i, P i ≠ 0) → (∀ i, (P i).natDegree ≤ k) →
      ∀ u₀ b : ℝ, 2 ≤ u₀ → 0 < b → b ≤ 1 → ∀ ε : ℝ, 0 ≤ ε →
      gaussianCoefficientMeasure.real {sample | ∀ i : Fin N,
        |filteredGaussianProcess (P i) (u₀ + b * (i.val : ℝ)) sample| ≤ ε} ≤
      Real.exp (B * (N : ℝ) / b) * (2 * ε) ^ N := by
  obtain ⟨c, hc, hBox⟩ := filteredGaussian_grid_small_box_bound k
  obtain ⟨B, hB, hExp⟩ := inverse_sqrt_sampling_power_exp_bound hc
    (by positivity : 0 ≤ (2 * (k : ℝ) + 1) * Real.pi ^ 2 / 2)
  refine ⟨B, hB, ?_⟩
  intro N P hP hDegree u₀ b hu₀ hb hb₁ ε hε
  have hFactor := hExp b hb hb₁ N
  simp only [neg_div] at hFactor
  exact (hBox N P hP hDegree u₀ b hu₀ hb hb₁ ε hε).trans
    (mul_le_mul_of_nonneg_right hFactor (pow_nonneg (by positivity) N))

theorem filteredGaussian_short_cell_small_box (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k →
      ∀ a L : ℝ, 2 ≤ a → 0 < L → L ≤ 1 → ∀ s : ℕ, ∀ ε : ℝ, 0 ≤ ε →
      gaussianCoefficientMeasure.real {sample | ∀ i : Fin s,
        |filteredGaussianProcess P (gaussianShortCellGrid a L s i) sample| ≤ ε} ≤
      Real.exp (B * (s : ℝ) * ((s : ℝ) + 1) / L) * (2 * ε) ^ s := by
  obtain ⟨B, hB, hGridBox⟩ := filteredGaussian_grid_small_box_exponential k
  refine ⟨B, hB, ?_⟩
  intro P hP hDegree a L ha hL hL₁ s ε hε
  let d : ℝ := L / ((s : ℝ) + 1)
  have hd : 0 < d := div_pos hL (by positivity)
  have hd₁ : d ≤ 1 := (div_le_iff₀ (by positivity : 0 < (s : ℝ) + 1)).mpr
    (by linarith only [hL₁, Nat.cast_nonneg (α := ℝ) s])
  have h := hGridBox s (fun _ => P) (fun _ => hP) (fun _ => hDegree) (a + d) d
    (ha.trans (le_add_of_nonneg_right hd.le)) hd hd₁ ε hε
  have hGrid (i : Fin s) : a + d + d * (i.val : ℝ) = gaussianShortCellGrid a L s i := by
    dsimp only [gaussianShortCellGrid, d]
    ring
  simp_rw [hGrid] at h
  convert h using 1
  dsimp only [d]
  congr 2
  field_simp

end KacFiniteMomentLimitSet
