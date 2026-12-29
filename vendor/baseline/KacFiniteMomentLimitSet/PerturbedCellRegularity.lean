import KacFiniteMomentLimitSet.AnalyticRealRegularity
import KacFiniteMomentLimitSet.PerturbedIntervalCellBound

set_option autoImplicit false

open Set Metric Complex KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem perturbed_interval_cell_regularity {F H : ℂ → ℂ}
    {a b L R rA rH δ : ℝ} {s : ℕ}
    (hab : a ≤ b) (hL : 0 < L) (hRadius : 2 * L < R)
    (hRA : R + L ≤ rA) (hRH : R + L ≤ rH) (hδ : 0 ≤ δ)
    (hF : ∀ i : Fin (realIntervalCellCount a b L), ∀ z : ℂ,
      ‖z - (realIntervalCellLeft a L i.val : ℂ)‖ ≤ rA → AnalyticAt ℂ F z)
    (hH : AnalyticOnNhd ℂ H (closedRealTube a b rH))
    (hHBound : ∀ z ∈ closedRealTube a b rH, ‖H z‖ ≤ δ)
    (hCell : ∀ i : Fin (realIntervalCellCount a b L), ∃ j : Fin s,
      2 * δ < ‖F (gaussianShortCellGrid (realIntervalCellLeft a L i.val) L s j : ℂ)‖) :
    RegularAnalyticRealInterval (F + H) a b := by
  classical
  choose j hj using hCell
  let c (i : Fin (realIntervalCellCount a b L)) : ℝ :=
    gaussianShortCellGrid (realIntervalCellLeft a L i.val) L s (j i)
  have hc (i : Fin (realIntervalCellCount a b L)) :
      c i ∈ Icc (realIntervalCellLeft a L i.val) (realIntervalCellLeft a L i.val + L) :=
    gaussianShortCellGrid_mem hL.le s (j i)
  have hSubset (i : Fin (realIntervalCellCount a b L)) :
      closedBall (c i : ℂ) R ⊆ closedRealTube a b rH :=
    cell_disk_subset_closedRealTube hL.le (realIntervalCellLeft_mem hab hL i) (hc i) hRH
  have hAnalytic (i : Fin (realIntervalCellCount a b L)) :
      AnalyticOnNhd ℂ (F + H) (closedBall (c i : ℂ) (2 * L)) := by
    intro z hz
    have hzR := closedBall_subset_closedBall hRadius.le hz
    exact (hF i z ((disk_distance_from_cell_left hL.le (hc i) hzR).trans hRA)).add
      (hH z (hSubset i hzR))
  have hNonzero (i : Fin (realIntervalCellCount a b L)) : (F + H) (c i : ℂ) ≠ 0 := by
    have hR : 0 < R := (by positivity : 0 < 2 * L).trans hRadius
    have hSmall := hHBound (c i : ℂ) (hSubset i (mem_closedBall_self hR.le))
    have hLower := norm_add_lower_of_small_perturbation hSmall (hj i).le (le_refl ‖F (c i : ℂ)‖)
    have hNorm : 0 < ‖F (c i : ℂ)‖ := (by linarith only [hδ] : 0 ≤ 2 * δ).trans_lt (hj i)
    exact norm_pos_iff.mp ((half_pos hNorm).trans_le hLower)
  exact regular_analytic_real_interval_of_disk_cover (fun i => (c i : ℂ)) (fun _ => 2 * L)
    (fun _ => by positivity) hAnalytic hNonzero (selected_short_cell_disks_cover hab hL j)

end KacFiniteMomentLimitSet
