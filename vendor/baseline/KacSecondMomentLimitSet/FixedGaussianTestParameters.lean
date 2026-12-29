import KacFiniteMomentLimitSet.GaussianCellGrid

set_option autoImplicit false

open KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

theorem exists_fixed_gaussian_cell_test_parameters {M Λ : ℝ} (hM : 1 ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ m : ℕ,
      M / ((m : ℝ) + 1) ≤ δ ∧
      2 * (4 * δ) ≤ Real.exp (-Λ) ∧
      ((m : ℝ) + 2) * (8 * (2 * δ) ^ 2) ≤ Real.exp (-Λ) := by
  let δ := min (1 / 2) (Real.exp (-Λ) / (64 * (M + 3)))
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
  have hδone : δ ≤ 1 := by linarith only [hδhalf]
  have hBudget : 64 * (M + 3) * δ ≤ Real.exp (-Λ) := by
    have hMin : δ ≤ Real.exp (-Λ) / (64 * (M + 3)) := min_le_right _ _
    have hh := (le_div_iff₀ (show 0 < 64 * (M + 3) by positivity)).mp hMin
    nlinarith only [hh]
  let m := gaussianCellJetGridSize M 1 δ
  have hSize := gaussianCellJetGrid_size hMpos.le (by norm_num : (1 : ℝ) ≤ 1) hδ hδone
  change (m : ℝ) + 2 ≤ (M + 3) * 1 / δ at hSize
  have hSizeδ : ((m : ℝ) + 2) * δ ≤ M + 3 := by
    have hh := (le_div_iff₀ hδ).mp hSize
    simpa only [mul_one] using hh
  refine ⟨δ, hδ, by linarith only [hδhalf], m, ?_, ?_, ?_⟩
  · simpa only [mul_one] using gaussianCellJetGrid_mesh M 1 hδ
  · have hh := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ 64 * (M + 3) by linarith only [hM]) hδ.le
    nlinarith only [hh, hBudget]
  · have hh := mul_le_mul_of_nonneg_right hSizeδ (show 0 ≤ 32 * δ by positivity)
    have hExtra := mul_nonneg (show 0 ≤ M + 3 by positivity) hδ.le
    nlinarith only [hh, hBudget, hExtra]

end KacSecondMomentLimitSet
