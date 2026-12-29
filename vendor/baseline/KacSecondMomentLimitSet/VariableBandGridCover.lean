import KacSecondMomentLimitSet.CompressionBandWidths
import KacFiniteMomentLimitSet.GridIntervalPacking

set_option autoImplicit false

open Set Finset KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

noncomputable def indexedBandCells {ι : Type*} (S : Finset ι) (lo hi : ι → ℝ)
    (N : ℕ) (a L : ℝ) : Finset (Fin N) := by
  classical
  exact S.biUnion (fun b => univ.filter (fun i =>
    realIntervalCellLeft a L i.val ≤ hi b ∧ lo b ≤ realIntervalCellLeft a L i.val + L))

theorem indexed_band_cells_card_bound {ι : Type*} (S : Finset ι) (lo hi : ι → ℝ)
    (N : ℕ) (a L : ℝ) (hL : 0 < L) (hIntervals : ∀ b ∈ S, lo b ≤ hi b) :
    ((indexedBandCells S lo hi N a L).card : ℝ) ≤ ∑ b ∈ S, ((hi b - lo b) / L + 2) := by
  classical
  let F (b : ι) : Finset (Fin N) := univ.filter (fun i =>
    realIntervalCellLeft a L i.val ≤ hi b ∧ lo b ≤ realIntervalCellLeft a L i.val + L)
  have hOne (b : ι) (hb : b ∈ S) : ((F b).card : ℝ) ≤ (hi b - lo b) / L + 2 := by
    let J := (F b).image Fin.val
    have hCard : J.card = (F b).card := card_image_of_injective _ Fin.val_injective
    have hBounds (j : ℕ) (hj : j ∈ J) : a + L * (j : ℝ) ≤ hi b + 0 ∧ lo b - 0 ≤ a + L * (j : ℝ) + L := by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      simpa only [add_zero, sub_zero, realIntervalCellLeft] using (mem_filter.mp hi).2
    have hh := real_grid_cell_indices_card_le hL (by norm_num : (0 : ℝ) ≤ 0) (hIntervals b hb) J hBounds
    simpa only [hCard, mul_zero, add_zero] using hh
  calc
    _ ≤ ∑ b ∈ S, ((F b).card : ℝ) := by exact_mod_cast (card_biUnion_le (s := S) (t := F))
    _ ≤ _ := sum_le_sum (fun b hb => hOne b hb)

theorem cell_meeting_indexed_band_mem {ι : Type*} {S : Finset ι} {lo hi : ι → ℝ}
    {N : ℕ} {a L : ℝ} {b : ι} (hb : b ∈ S) {i : Fin N} {x : ℝ}
    (hx : x ∈ Icc (realIntervalCellLeft a L i.val) (realIntervalCellLeft a L i.val + L))
    (hBand : x ∈ Icc (lo b) (hi b)) : i ∈ indexedBandCells S lo hi N a L := by
  classical
  apply mem_biUnion.mpr
  refine ⟨b, hb, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  exact ⟨hx.1.trans hBand.2, hBand.1.trans hx.2⟩

theorem compression_grid_cell_budget {ι : Type*} (S : Finset ι) (τ ω : ι → ℝ)
    {q : ℕ} (hq : 1 ≤ q) {C w ρ : ℝ} (hC : 1 ≤ C) (hw : 0 ≤ w) (hρ : 0 ≤ ρ)
    (hω : ∀ b ∈ S, 0 ≤ ω b) (N : ℕ) (a : ℝ) :
    ((indexedBandCells S (fun b => τ b - shallowCompressionWidth (ω b) w - 2 * ρ)
        (fun b => τ b + deepCompressionWidth q C (ω b) w + 2 * ρ) N a 1).card : ℝ) ≤
      ((35 + (1 / 2) * (Real.log (q : ℝ) + (1 + w) / q) +
        (w + Real.log C) / (2 * (q : ℝ) + 2)) + 4 * ρ) * S.card + (∑ b ∈ S, ω b) / q := by
  have hIntervals (b : ι) (hb : b ∈ S) : τ b - shallowCompressionWidth (ω b) w - 2 * ρ ≤
      τ b + deepCompressionWidth q C (ω b) w + 2 * ρ := by
    have hLog : 0 ≤ Real.log (1 + ω b + w) := Real.log_nonneg (by linarith only [hω b hb, hw])
    have hDeep : 1 ≤ deepCompressionWidth q C (ω b) w := le_max_left _ _
    dsimp only [shallowCompressionWidth]
    linarith only [hLog, hDeep, hρ]
  have hGrid := indexed_band_cells_card_bound S
    (fun b => τ b - shallowCompressionWidth (ω b) w - 2 * ρ)
    (fun b => τ b + deepCompressionWidth q C (ω b) w + 2 * ρ) N a 1 (by norm_num) hIntervals
  have hWidths := finite_compression_width_budget S ω hq hC hw hρ hω
  have hId : (∑ b ∈ S, ((τ b + deepCompressionWidth q C (ω b) w + 2 * ρ -
      (τ b - shallowCompressionWidth (ω b) w - 2 * ρ)) / 1 + 2)) =
      (∑ b ∈ S, (shallowCompressionWidth (ω b) w + deepCompressionWidth q C (ω b) w + 4 * ρ)) + 2 * S.card := by
    calc
      _ = ∑ b ∈ S, ((shallowCompressionWidth (ω b) w + deepCompressionWidth q C (ω b) w + 4 * ρ) + 2) := by
        apply sum_congr rfl
        intro b hb
        ring
      _ = _ := by rw [sum_add_distrib]; simp; ring
  rw [hId] at hGrid
  linarith only [hGrid, hWidths]

end KacSecondMomentLimitSet
