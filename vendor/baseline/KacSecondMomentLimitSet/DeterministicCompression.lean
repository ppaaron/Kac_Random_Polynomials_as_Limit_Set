import KacSecondMomentLimitSet.FiniteBlockCompression
import KacSecondMomentLimitSet.VariableBandGridCover
import KacSecondMomentLimitSet.OpenBandComplementComponents
import KacSecondMomentLimitSet.CompressionParameterOrder

set_option autoImplicit false

open Polynomial Metric Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 3000000 in
theorem deterministic_geometric_block_compression
    (B : Finset (Bool × ℕ)) (a : (Bool × ℕ) → ℕ → ℝ) (l n : (Bool × ℕ) → ℕ)
    (m A ω : (Bool × ℕ) → ℝ) {τ L w ρ u v : ℝ} (hL : 0 < L)
    (hw : 0 ≤ w) (hρ : 0 ≤ ρ) (hρsmall : ρ ≤ 1 / 4) (huv : u ≤ v) (hu : ρ ≤ u)
    {q : ℕ} (hq : 1 ≤ q)
    (hm : ∀ i ∈ B, 0 < m i) (hA : ∀ i ∈ B, 0 ≤ A i) (hω : ∀ i ∈ B, 0 ≤ ω i)
    (hAω : ∀ i ∈ B, A i ≤ Real.exp (ω i))
    (hDegree : ∀ i ∈ B, ((l i + n i : ℕ) : ℝ) ≤ 2 * m i)
    (hPrefix : ∀ i ∈ B, ∀ k ≤ n i, |∑ j ∈ range (k + 1), a i j| ≤ A i * Real.sqrt (m i))
    (hSupport : ∀ i ∈ B, m i ≤ (l i : ℝ) ∨ (1 / 2) * Real.log (m i) + 1 ≤ u - ρ)
    (hCenters : ∀ i ∈ B, (1 / 2) * Real.log (m i) = τ + L * (i.2 : ℝ)) :
    ∃ G : Set ℝ, IsCompact G ∧ G ⊆ Icc u v ∧
      (connectedComponentsOfSet G).Finite ∧ (connectedComponentsOfSet G).ncard ≤ B.card + 1 ∧
      ∃ E : Finset (Fin (realIntervalCellCount u v 1)),
        (E.card : ℝ) ≤ compressionCellCost q w ρ * B.card + (∑ i ∈ B, ω i) / q ∧
        (∀ x ∈ Icc u v, x ∉ G → ∃ i ∈ E,
          x ∈ Icc (realIntervalCellLeft u 1 i.val) (realIntervalCellLeft u 1 i.val + 1)) ∧
        ∀ c d : ℝ, c ≤ d → Icc c d ⊆ G →
          ∃ P : ℝ[X], P.natDegree ≤ q ∧ ∀ z ∈ closedRealTube c d ρ,
          ‖(∑ i ∈ B, (Complex.cosh z)⁻¹ * (realShiftedBlockPolynomial (a i) (l i) (n i)).eval₂ Complex.ofRealHom (Complex.tanh z)) -
            (Complex.cosh z)⁻¹ * P.eval₂ Complex.ofRealHom (Complex.tanh z)‖ ≤
            (2 * Real.exp L * (1 + 2 / L)) * Real.exp (-w) := by
  classical
  let lo (i : Bool × ℕ) := (1 / 2) * Real.log (m i) - shallowCompressionWidth (ω i) w - 2 * ρ - 1
  let hi (i : Bool × ℕ) := (1 / 2) * Real.log (m i) + deepCompressionWidth q (blockTaylorConstant q) (ω i) w + 2 * ρ + 1
  let G := intervalOutsideOpenBands u v B lo hi
  let N := realIntervalCellCount u v 1
  let E := indexedBandCells B lo hi N u 1
  have hComponents := intervalOutsideOpenBands_component_bound u v B lo hi
  refine ⟨G, intervalOutsideOpenBands_isCompact u v B lo hi, (fun _ hx => hx.1),
    hComponents.1, hComponents.2, E, ?_, ?_, ?_⟩
  · have hGrid := compression_grid_cell_budget B (fun i => (1 / 2) * Real.log (m i)) ω hq
      (blockTaylorConstant_ge_one q) hw (show 0 ≤ ρ + 1 / 2 by positivity) hω N u
    have hEq : E = indexedBandCells B
        (fun i => (1 / 2) * Real.log (m i) - shallowCompressionWidth (ω i) w - 2 * (ρ + 1 / 2))
        (fun i => (1 / 2) * Real.log (m i) + deepCompressionWidth q (blockTaylorConstant q) (ω i) w + 2 * (ρ + 1 / 2)) N u 1 := by
      dsimp only [E, lo, hi]
      congr 1 <;> funext i <;> ring
    rw [hEq]
    refine hGrid.trans_eq ?_
    dsimp only [compressionCellCost]
    ring
  · intro x hx hxG
    have hBand : ∃ j ∈ B, x ∈ Ioo (lo j) (hi j) := by
      by_contra hNo
      apply hxG
      refine ⟨hx, mem_iInter.mpr (fun j => mem_iInter.mpr (fun hj => ?_))⟩
      exact fun hIn => hNo ⟨j, hj, hIn⟩
    obtain ⟨j, hj, hIn⟩ := hBand
    obtain ⟨i, hiCell⟩ := realIntervalCells_cover huv (by norm_num : (0 : ℝ) < 1) hx
    exact ⟨i, cell_meeting_indexed_band_mem hj hiCell ⟨hIn.1.le, hIn.2.le⟩, hiCell⟩
  · intro c d hcd hInside
    have hc : u ≤ c := (hInside ⟨le_rfl, hcd⟩).1.1
    have hAvoid (i : Bool × ℕ) (hiB : i ∈ B) (x : ℝ) (hx : x ∈ Icc c d) :
        x ∉ Icc ((1 / 2) * Real.log (m i) - shallowCompressionWidth (ω i) w - 2 * ρ)
          ((1 / 2) * Real.log (m i) + deepCompressionWidth q (blockTaylorConstant q) (ω i) w + 2 * ρ) := by
      have hNo : x ∉ Ioo (lo i) (hi i) := mem_iInter.mp (mem_iInter.mp (hInside hx).2 i) hiB
      intro hBad
      apply hNo
      constructor <;> dsimp only [lo, hi] <;> linarith only [hBad.1, hBad.2]
    have hSupport' (i : Bool × ℕ) (hiB : i ∈ B) :
        m i ≤ (l i : ℝ) ∨ (1 / 2) * Real.log (m i) + 1 ≤ c - ρ := by
      rcases hSupport i hiB with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith only [h, hc])
    obtain ⟨P, hPdegree, hP⟩ := finite_block_compression_on_interval B a l n m A ω hw hρ hcd q
      hm hA hω hAω hDegree hPrefix hSupport' hAvoid
      (logarithmic_centers_lattice_budget B m hL hCenters)
    refine ⟨P, hPdegree, ?_⟩
    intro z hz
    have hTube := closed_real_tube_coordinate_bounds hz
    exact hP z hz (by linarith only [hTube.1, hc, hu]) (hTube.2.2.trans hρsmall)

end KacSecondMomentLimitSet
