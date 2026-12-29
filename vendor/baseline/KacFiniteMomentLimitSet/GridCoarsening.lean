import KacFiniteMomentLimitSet.RealIntervalCells

set_option autoImplicit false

open Set

namespace KacFiniteMomentLimitSet

noncomputable def gridCoarseningFactor (L : ℝ) : ℕ := ⌈1 / (16 * L)⌉₊

theorem gridCoarseningFactor_bounds {L : ℝ} (hL : 0 < L) (hL₁ : L ≤ 1) :
    0 < gridCoarseningFactor L ∧
      1 / 16 ≤ L * (gridCoarseningFactor L : ℝ) ∧
        L * (gridCoarseningFactor L : ℝ) ≤ 1 := by
  have hRatio : 0 < 1 / (16 * L) := by positivity
  have hM : 0 < gridCoarseningFactor L := Nat.ceil_pos.mpr hRatio
  have hCeil := Nat.le_ceil (1 / (16 * L))
  change 1 / (16 * L) ≤ (gridCoarseningFactor L : ℝ) at hCeil
  have hLower : 1 / 16 ≤ L * (gridCoarseningFactor L : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hCeil hL.le
    have he : L * (1 / (16 * L)) = 1 / 16 := by field_simp
    rwa [he] at h
  refine ⟨hM, hLower, ?_⟩
  by_cases hLarge : 1 / 16 ≤ L
  · have hRatio₁ : 1 / (16 * L) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [hLarge])
    have hNat : gridCoarseningFactor L ≤ 1 := Nat.ceil_le.mpr (by exact_mod_cast hRatio₁)
    have hEq : gridCoarseningFactor L = 1 := by omega
    simpa only [hEq, Nat.cast_one, mul_one] using hL₁
  · have hCeilUpper := Nat.ceil_lt_add_one hRatio.le
    change (gridCoarseningFactor L : ℝ) < 1 / (16 * L) + 1 at hCeilUpper
    have h := mul_lt_mul_of_pos_left hCeilUpper hL
    have he : L * (1 / (16 * L) + 1) = 1 / 16 + L := by field_simp
    rw [he] at h
    linarith only [h, hLarge]

theorem realIntervalCellLeft_coarse_step (a L : ℝ) (M j : ℕ) :
    realIntervalCellLeft a (L * (M : ℝ)) (j + 1) - realIntervalCellLeft a (L * (M : ℝ)) j =
      L * (M : ℝ) := by
  simp only [realIntervalCellLeft, Nat.cast_add, Nat.cast_one]
  ring

theorem coarse_cell_fine_origin (a L : ℝ) (M j i : ℕ) :
    realIntervalCellLeft (realIntervalCellLeft a (L * (M : ℝ)) j) L i =
      realIntervalCellLeft a L (j * M + i) := by
  simp only [realIntervalCellLeft, Nat.cast_add, Nat.cast_mul]
  ring

end KacFiniteMomentLimitSet
