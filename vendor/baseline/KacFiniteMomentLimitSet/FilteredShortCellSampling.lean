import KacFiniteMomentLimitSet.FilteredSamplingSmallBall
import KacFiniteMomentLimitSet.ShortCellSamplingBudget
import KacFiniteMomentLimitSet.ComplexGridBudget

set_option autoImplicit false

open Polynomial MeasureTheory KacLimitSet2611 Filter Finset Set
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem filtered_short_cell_sampling_tail (k : ℕ) {κ c₀ C₀ L : ℝ}
    (hκ : 1 / 2 < κ) (hκ₁ : κ < 1) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hL : 0 < L) (hL₁ : L ≤ 1) (D : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ T : ℝ in atTop,
      ∀ m : ℕ, (m : ℝ) ≤ C₀ * (1 + T ^ κ) →
      ∀ P : Fin m → ℝ[X], (∀ i, P i ≠ 0) → (∀ i, (P i).natDegree ≤ k) →
      ∀ a : Fin m → ℝ, (∀ i, 2 ≤ a i) →
      gaussianCoefficientMeasure.real {sample | ∃ i : Fin m, ∀ j : Fin (shortCellSampleNumber A κ T),
        |filteredGaussianProcess (P i) (gaussianShortCellGrid (a i) L (shortCellSampleNumber A κ T) j) sample| ≤
          2 * Real.exp (-c₀ * T ^ κ)} ≤ Real.exp (-D * T) := by
  obtain ⟨B, hB, hBox⟩ := filteredGaussian_short_cell_small_box k
  obtain ⟨A, hA, hBudget⟩ := eventually_short_cell_sampling_exponential hκ hκ₁ hc₀ hB hL (D := D)
  have hCells := eventually_stretched_exp_linear_lower (κ := 1) (L := 1) (by norm_num) (by norm_num) (2 * C₀)
  simp only [Real.rpow_one, one_mul] at hCells
  refine ⟨A, hA, ?_⟩
  filter_upwards [hBudget, hCells, eventually_ge_atTop (1 : ℝ)] with T hBudget hCells hT
  intro m hm P hP hDegree a ha
  let s := shortCellSampleNumber A κ T
  let E (i : Fin m) : Set (ℕ → ℝ) := {sample | ∀ j : Fin s,
    |filteredGaussianProcess (P i) (gaussianShortCellGrid (a i) L s j) sample| ≤ 2 * Real.exp (-c₀ * T ^ κ)}
  have hOne (i : Fin m) : gaussianCoefficientMeasure.real (E i) ≤ Real.exp (-(D + 2) * T) := by
    have h := hBox (P i) (hP i) (hDegree i) (a i) L (ha i) hL hL₁ s
      (2 * Real.exp (-c₀ * T ^ κ)) (by positivity)
    have hTwo : 2 * (2 * Real.exp (-c₀ * T ^ κ)) = 4 * Real.exp (-c₀ * T ^ κ) := by ring
    rw [hTwo] at h
    exact h.trans hBudget
  have hPow : T ^ κ ≤ T := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT hκ₁.le
  have hmExp : (m : ℝ) ≤ Real.exp T := by
    have hScale := mul_le_mul_of_nonneg_left (by linarith only [hPow, hT] : 1 + T ^ κ ≤ 2 * T) hC₀.le
    exact hm.trans (hScale.trans (by nlinarith only [hCells]))
  have hEvent : {sample | ∃ i : Fin m, ∀ j : Fin s,
      |filteredGaussianProcess (P i) (gaussianShortCellGrid (a i) L s j) sample| ≤ 2 * Real.exp (-c₀ * T ^ κ)} = ⋃ i, E i := by
    ext sample
    simp only [E, mem_setOf_eq, mem_iUnion]
  change gaussianCoefficientMeasure.real {sample | ∃ i : Fin m, ∀ j : Fin s,
    |filteredGaussianProcess (P i) (gaussianShortCellGrid (a i) L s j) sample| ≤ 2 * Real.exp (-c₀ * T ^ κ)} ≤ _
  rw [hEvent]
  calc
    _ ≤ ∑ i : Fin m, gaussianCoefficientMeasure.real (E i) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _i : Fin m, Real.exp (-(D + 2) * T) := sum_le_sum (fun i _ => hOne i)
    _ = (m : ℝ) * Real.exp (-(D + 2) * T) := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ Real.exp T * Real.exp (-(D + 2) * T) := mul_le_mul_of_nonneg_right hmExp (Real.exp_pos _).le
    _ = Real.exp (-(D + 1) * T) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-D * T) := Real.exp_le_exp.mpr (by nlinarith only [hT])

end KacFiniteMomentLimitSet
