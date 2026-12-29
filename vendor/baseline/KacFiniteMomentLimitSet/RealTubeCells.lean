import KacFiniteMomentLimitSet.RealIntervalCells

set_option autoImplicit false

open Set Metric Complex KacLimitSet2611

namespace KacFiniteMomentLimitSet

def closedRealTube (a b ρ : ℝ) : Set ℂ :=
  {z | ∃ x ∈ Icc a b, ‖z - (x : ℂ)‖ ≤ ρ}

theorem real_points_same_cell_distance {u x y L : ℝ}
    (hx : x ∈ Icc u (u + L)) (hy : y ∈ Icc u (u + L)) :
    ‖(x : ℂ) - (y : ℂ)‖ ≤ L := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith only [hx.1, hy.2], by linarith only [hx.2, hy.1]⟩

theorem disk_distance_from_cell_left {u c L R : ℝ} (hL : 0 ≤ L)
    (hc : c ∈ Icc u (u + L)) {z : ℂ} (hz : z ∈ closedBall (c : ℂ) R) :
    ‖z - (u : ℂ)‖ ≤ R + L := by
  have hCenter : ‖(c : ℂ) - (u : ℂ)‖ ≤ L := real_points_same_cell_distance hc
    ⟨le_refl _, le_add_of_nonneg_right hL⟩
  have hTriangle : ‖z - (u : ℂ)‖ ≤ ‖z - (c : ℂ)‖ + ‖(c : ℂ) - (u : ℂ)‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (z - (c : ℂ)) ((c : ℂ) - (u : ℂ))
  exact hTriangle.trans (add_le_add (mem_closedBall_iff_norm.mp hz) hCenter)

theorem cell_disk_subset_closedRealTube {a b u c L R ρ : ℝ}
    (hL : 0 ≤ L) (hu : u ∈ Icc a b) (hc : c ∈ Icc u (u + L)) (hBudget : R + L ≤ ρ) :
    closedBall (c : ℂ) R ⊆ closedRealTube a b ρ := by
  intro z hz
  exact ⟨u, hu, (disk_distance_from_cell_left hL hc hz).trans hBudget⟩

theorem realIntervalCell_grid_first (a L : ℝ) (i : ℕ) {s : ℕ} (hs : 0 < s) :
    gaussianShortCellGrid (realIntervalCellLeft a L i) L s ⟨0, hs⟩ =
      a + L / ((s : ℝ) + 1) + L * (i : ℝ) := by
  simp only [gaussianShortCellGrid, realIntervalCellLeft, Nat.cast_zero, zero_add, mul_one]
  ring

theorem selected_short_cell_disks_cover {a b L : ℝ} (hab : a ≤ b) (hL : 0 < L)
    {s : ℕ} (j : Fin (realIntervalCellCount a b L) → Fin s) :
    ∀ x ∈ Icc a b, ∃ i : Fin (realIntervalCellCount a b L),
      (x : ℂ) ∈ closedBall
        ((gaussianShortCellGrid (realIntervalCellLeft a L i.val) L s (j i) : ℝ) : ℂ) (2 * L) := by
  intro x hx
  obtain ⟨i, hi⟩ := realIntervalCells_cover hab hL hx
  refine ⟨i, mem_closedBall_iff_norm.mpr ?_⟩
  exact (real_points_same_cell_distance hi (gaussianShortCellGrid_mem hL.le s (j i))).trans
    (by linarith only [hL])

end KacFiniteMomentLimitSet
