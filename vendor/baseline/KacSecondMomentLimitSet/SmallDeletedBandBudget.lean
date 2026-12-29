import KacSecondMomentLimitSet.VariableBandGridCover
import KacSecondMomentLimitSet.CompressionTubeSides

set_option autoImplicit false

open Set Finset KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

noncomputable def smallDeletedBandCells {ι : Type*} (B : Finset ι) (center W : ι → ℝ)
    (w ρ a : ℝ) (N : ℕ) : Finset (Fin N) :=
  indexedBandCells B (fun i => center i - 2 * (w + W i) - 2 * ρ)
    (fun i => center i + 2 * (w + W i) + 2 * ρ) N a 1

theorem small_deleted_band_cells_budget {ι : Type*} (B : Finset ι) (center W : ι → ℝ)
    {w ρ a : ℝ} (hw : 0 ≤ w) (hρ : 0 ≤ ρ) (hW : ∀ i ∈ B, 0 ≤ W i) (N : ℕ) :
    ((smallDeletedBandCells B center W w ρ a N).card : ℝ) ≤
      (4 * w + 4 * ρ + 2) * B.card + 4 * ∑ i ∈ B, W i := by
  have hIntervals (i : ι) (hi : i ∈ B) :
      center i - 2 * (w + W i) - 2 * ρ ≤ center i + 2 * (w + W i) + 2 * ρ := by
    linarith only [hw, hρ, hW i hi]
  apply (indexed_band_cells_card_bound B _ _ N a 1 (by norm_num) hIntervals).trans_eq
  calc
    _ = ∑ i ∈ B, ((4 * w + 4 * ρ + 2) + 4 * W i) := by
      apply sum_congr rfl
      intro i hi
      ring
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]; ring

theorem outside_small_deleted_band_tube_distance {ι : Type*} {B : Finset ι} {center W : ι → ℝ}
    {w ρ a : ℝ} (hw : 0 ≤ w) (hρ : 0 ≤ ρ) (hW : ∀ i ∈ B, 0 ≤ W i)
    {N : ℕ} {j : Fin N} (hNot : j ∉ smallDeletedBandCells B center W w ρ a N)
    {z : ℂ} (hz : z ∈ closedRealTube (a + (j.val : ℝ)) (a + (j.val : ℝ) + 1) ρ) :
    ∀ i ∈ B, 2 * (w + W i) ≤ |z.re - center i| := by
  intro i hi
  have hAvoid (x : ℝ) (hx : x ∈ Icc (a + (j.val : ℝ)) (a + (j.val : ℝ) + 1)) :
      x ∉ Icc (center i - 2 * (w + W i) - 2 * ρ) (center i + 2 * (w + W i) + 2 * ρ) := by
    intro hIn
    have hx' : x ∈ Icc (realIntervalCellLeft a 1 j.val) (realIntervalCellLeft a 1 j.val + 1) := by
      simpa only [realIntervalCellLeft, one_mul] using hx
    exact hNot (cell_meeting_indexed_band_mem hi hx' hIn)
  have hRadius : 0 ≤ 2 * (w + W i) := by linarith only [hw, hW i hi]
  rcases interval_outside_padded_band_sides (by linarith : a + (j.val : ℝ) ≤ a + (j.val : ℝ) + 1)
    hRadius hRadius hρ hAvoid with hLeft | hRight
  · have hh := hLeft z hz
    rw [abs_of_nonpos (by linarith only [hh.2])]
    linarith only [hh.1]
  · have hh := hRight z hz
    rw [abs_of_nonneg hh.2]
    exact hh.1

end KacSecondMomentLimitSet
