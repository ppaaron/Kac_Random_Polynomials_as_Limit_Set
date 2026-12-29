import KacFiniteMomentLimitSet.PerturbedIntervalMultiplicity
import KacFiniteMomentLimitSet.RealTubeCells

set_option autoImplicit false

open Set Metric Complex KacLimitSet2611 Finset

namespace KacFiniteMomentLimitSet

theorem perturbed_interval_cell_log_bound {F H : ℂ → ℂ}
    {a b L R rG rA rH δ : ℝ} {s : ℕ}
    (hab : a ≤ b) (hL : 0 < L) (hs : 0 < s) (hRadius : 2 * L < R)
    (hRG : R + L ≤ rG / 2) (hRA : R + L ≤ rA) (hRH : R + L ≤ rH)
    (hδ : δ ≤ 1) (M : Fin (realIntervalCellCount a b L) → ℝ)
    (hM : ∀ i, 0 ≤ M i)
    (hF : ∀ i : Fin (realIntervalCellCount a b L), ∀ z : ℂ,
      ‖z - (realIntervalCellLeft a L i.val : ℂ)‖ ≤ rA → AnalyticAt ℂ F z)
    (hFBound : ∀ i : Fin (realIntervalCellCount a b L), ∀ z : ℂ,
      ‖z - (realIntervalCellLeft a L i.val : ℂ)‖ ≤ rG / 2 → ‖F z‖ ≤ M i)
    (hH : AnalyticOnNhd ℂ H (closedRealTube a b rH))
    (hHBound : ∀ z ∈ closedRealTube a b rH, ‖H z‖ ≤ δ)
    (hCell : ∀ i : Fin (realIntervalCellCount a b L), ∃ j : Fin s,
      2 * δ < ‖F (gaussianShortCellGrid (realIntervalCellLeft a L i.val) L s j : ℂ)‖)
    (hFirst : ∀ i : Fin (realIntervalCellCount a b L),
      F (gaussianShortCellGrid (realIntervalCellLeft a L i.val) L s ⟨0, hs⟩ : ℂ) ≠ 0) :
    (analyticRealIntervalMultiplicity (F + H) a b : ℝ) ≤
      (∑ i : Fin (realIntervalCellCount a b L), Real.log (2 * (1 + M i) /
        ‖F (gaussianShortCellGrid (realIntervalCellLeft a L i.val) L s ⟨0, hs⟩ : ℂ)‖)) /
          Real.log (R / (2 * L)) := by
  classical
  choose j hj using fun i : Fin (realIntervalCellCount a b L) =>
    exists_short_cell_maximum (fun x : ℝ => F (x : ℂ)) (realIntervalCellLeft a L i.val) L hs
  let c (i : Fin (realIntervalCellCount a b L)) : ℝ :=
    gaussianShortCellGrid (realIntervalCellLeft a L i.val) L s (j i)
  have hc (i : Fin (realIntervalCellCount a b L)) :
      c i ∈ Icc (realIntervalCellLeft a L i.val) (realIntervalCellLeft a L i.val + L) :=
    gaussianShortCellGrid_mem hL.le s (j i)
  have hDist (i : Fin (realIntervalCellCount a b L)) {z : ℂ} (hz : z ∈ closedBall (c i : ℂ) R) :
      ‖z - (realIntervalCellLeft a L i.val : ℂ)‖ ≤ R + L :=
    disk_distance_from_cell_left hL.le (hc i) hz
  have hSubset (i : Fin (realIntervalCellCount a b L)) :
      closedBall (c i : ℂ) R ⊆ closedRealTube a b rH :=
    cell_disk_subset_closedRealTube hL.le (realIntervalCellLeft_mem hab hL i) (hc i) hRH
  apply perturbed_interval_multiplicity_log_bound (fun i => (c i : ℂ)) M
    (fun i => ‖F (gaussianShortCellGrid (realIntervalCellLeft a L i.val) L s ⟨0, hs⟩ : ℂ)‖)
    (by positivity) hRadius hM hδ
  · intro i
    exact norm_pos_iff.mpr (hFirst i)
  · intro i z hz
    exact hF i z ((hDist i hz).trans hRA)
  · intro i
    exact hH.mono (hSubset i)
  · intro i z hz
    exact hFBound i z ((hDist i (sphere_subset_closedBall hz)).trans hRG)
  · intro i z hz
    exact hHBound z (hSubset i hz)
  · intro i
    obtain ⟨j₀, hj₀⟩ := hCell i
    exact (hj₀.trans_le (hj i j₀)).le
  · intro i
    exact hj i ⟨0, hs⟩
  · exact selected_short_cell_disks_cover hab hL j

end KacFiniteMomentLimitSet
