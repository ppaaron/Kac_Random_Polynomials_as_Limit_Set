import KacLimitSet2611.GaussianShortCellTail

set_option autoImplicit false

open Set Finset KacLimitSet2611

namespace KacFiniteMomentLimitSet

noncomputable def realIntervalCellCount (a b L : ℝ) : ℕ := ⌊(b - a) / L⌋₊ + 1

noncomputable def realIntervalCellLeft (a L : ℝ) (i : ℕ) : ℝ := a + L * (i : ℝ)

theorem realIntervalCellCount_positive (a b L : ℝ) : 0 < realIntervalCellCount a b L := Nat.zero_lt_succ _

theorem realIntervalCellCount_upper {a b L : ℝ} (hab : a ≤ b) (hL : 0 < L) :
    (realIntervalCellCount a b L : ℝ) ≤ (b - a) / L + 1 := by
  have h := Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hL.le)
  simpa only [realIntervalCellCount, Nat.cast_add, Nat.cast_one] using add_le_add h (le_refl (1 : ℝ))

theorem realIntervalCellLeft_mem {a b L : ℝ} (hab : a ≤ b) (hL : 0 < L)
    (i : Fin (realIntervalCellCount a b L)) : realIntervalCellLeft a L i.val ∈ Icc a b := by
  have hi : i.val ≤ ⌊(b - a) / L⌋₊ := Nat.le_of_lt_succ i.isLt
  have hFloor := Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hL.le)
  have hiReal : (i.val : ℝ) ≤ (b - a) / L := (Nat.cast_le.mpr hi).trans hFloor
  have hUpper : L * (i.val : ℝ) ≤ b - a := by
    have h := mul_le_mul_of_nonneg_left hiReal hL.le
    simpa only [mul_div_cancel₀ _ hL.ne'] using h
  exact ⟨le_add_of_nonneg_right (mul_nonneg hL.le (Nat.cast_nonneg _)), by
    dsimp only [realIntervalCellLeft]
    linarith only [hUpper]⟩

theorem realIntervalCells_cover {a b L : ℝ} (hab : a ≤ b) (hL : 0 < L) {x : ℝ} (hx : x ∈ Icc a b) :
    ∃ i : Fin (realIntervalCellCount a b L), x ∈ Icc (realIntervalCellLeft a L i.val) (realIntervalCellLeft a L i.val + L) := by
  have hRatio : 0 ≤ (x - a) / L := div_nonneg (sub_nonneg.mpr hx.1) hL.le
  let j : ℕ := ⌊(x - a) / L⌋₊
  have hj : j ≤ ⌊(b - a) / L⌋₊ := Nat.floor_le_floor (div_le_div_of_nonneg_right (sub_le_sub_right hx.2 a) hL.le)
  let i : Fin (realIntervalCellCount a b L) := ⟨j, Nat.lt_succ_of_le hj⟩
  refine ⟨i, ?_, ?_⟩
  · have h := (le_div_iff₀ hL).mp (show (j : ℝ) ≤ (x - a) / L from Nat.floor_le hRatio)
    dsimp only [realIntervalCellLeft, i]
    nlinarith only [h]
  · have h := (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one ((x - a) / L))
    dsimp only [realIntervalCellLeft, i]
    nlinarith only [h]

theorem realIntervalCellCount_scaled_upper {a b L C U : ℝ} (hab : a ≤ b) (hL : 0 < L)
    (hU : 0 ≤ U) (hLength : b - a ≤ C * (1 + U)) :
    (realIntervalCellCount a b L : ℝ) ≤ (C / L + 1) * (1 + U) := by
  have hRatio := div_le_div_of_nonneg_right hLength hL.le
  have h := realIntervalCellCount_upper hab hL
  linear_combination h + hRatio + hU

theorem exists_short_cell_maximum (f : ℝ → ℂ) (a L : ℝ) {s : ℕ} (hs : 0 < s) :
    ∃ j : Fin s, ∀ i : Fin s,
      ‖f (gaussianShortCellGrid a L s i)‖ ≤ ‖f (gaussianShortCellGrid a L s j)‖ := by
  have hNonempty : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, mem_univ _⟩
  obtain ⟨j, _, hMax⟩ := (univ : Finset (Fin s)).exists_max_image (fun i => ‖f (gaussianShortCellGrid a L s i)‖) hNonempty
  exact ⟨j, fun i => hMax i (mem_univ i)⟩

end KacFiniteMomentLimitSet
