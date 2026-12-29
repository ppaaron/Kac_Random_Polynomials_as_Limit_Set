import KacFiniteMomentLimitSet.PerturbedIntervalMultiplicity
import KacFiniteMomentLimitSet.AnalyticRealRegularity
import KacFiniteMomentLimitSet.RealTubeCells

set_option autoImplicit false

open Set Metric Complex KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem perturbed_single_cell_count_bound {F H : ℂ → ℂ}
    {u c L R rG rA rH M δ η : ℝ}
    (hL : 0 < L) (hc : c ∈ Icc u (u + L)) (hRadius : 2 * L < R)
    (hRG : R + L ≤ rG / 2) (hRA : R + L ≤ rA) (hRH : R + L ≤ rH)
    (hM : 0 ≤ M) (hδ₁ : δ ≤ 1) (hδη : δ ≤ η) (hη : 0 < η)
    (hF : ∀ z : ℂ, ‖z - (u : ℂ)‖ ≤ rA → AnalyticAt ℂ F z)
    (hFBound : ∀ z : ℂ, ‖z - (u : ℂ)‖ ≤ rG / 2 → ‖F z‖ ≤ M)
    (hH : AnalyticOnNhd ℂ H (closedRealTube u (u + L) rH))
    (hHBound : ∀ z ∈ closedRealTube u (u + L) rH, ‖H z‖ ≤ δ)
    (hCenter : 2 * η ≤ ‖F (c : ℂ)‖) :
    RegularAnalyticRealInterval (F + H) u (u + L) ∧
      (analyticRealIntervalMultiplicity (F + H) u (u + L) : ℝ) ≤
        Real.log (2 * (1 + M) / η) / Real.log (R / (2 * L)) := by
  have hR : 0 < R := (by positivity : 0 < 2 * L).trans hRadius
  have hSubset : closedBall (c : ℂ) R ⊆ closedRealTube u (u + L) rH :=
    cell_disk_subset_closedRealTube hL.le ⟨le_refl u, by linarith only [hL]⟩ hc hRH
  have hFAnalytic : AnalyticOnNhd ℂ F (closedBall (c : ℂ) R) :=
    fun z hz => hF z ((disk_distance_from_cell_left hL.le hc hz).trans hRA)
  have hHAnalytic := hH.mono hSubset
  have hCenter' : 2 * δ ≤ ‖F (c : ℂ)‖ := (by linarith only [hδη] : 2 * δ ≤ 2 * η).trans hCenter
  have hReference : η ≤ ‖F (c : ℂ)‖ := by linarith only [hCenter, hη]
  have hLower := norm_add_lower_of_small_perturbation
    (hHBound (c : ℂ) (hSubset (mem_closedBall_self hR.le))) hCenter' hReference
  have hNonzero : (F + H) (c : ℂ) ≠ 0 := norm_pos_iff.mp ((half_pos hη).trans_le hLower)
  have hInner : AnalyticOnNhd ℂ (F + H) (closedBall (c : ℂ) (2 * L)) :=
    (hFAnalytic.add hHAnalytic).mono (closedBall_subset_closedBall hRadius.le)
  have hCover (x : ℝ) (hx : x ∈ Icc u (u + L)) : (x : ℂ) ∈ closedBall (c : ℂ) (2 * L) :=
    mem_closedBall_iff_norm.mpr ((real_points_same_cell_distance hx hc).trans (by linarith only [hL]))
  refine ⟨regular_analytic_real_interval_of_disk_cover (fun _ : Unit => (c : ℂ)) (fun _ => 2 * L)
    (fun _ => by positivity) (fun _ => hInner) (fun _ => hNonzero) (fun x hx => ⟨(), hCover x hx⟩), ?_⟩
  have h := perturbed_interval_multiplicity_log_bound (fun _ : Unit => (c : ℂ))
    (fun _ => M) (fun _ => η) (by positivity) hRadius (fun _ => hM) hδ₁ (fun _ => hη)
    (fun _ => hFAnalytic) (fun _ => hHAnalytic)
    (fun _ z hz => hFBound z ((disk_distance_from_cell_left hL.le hc (sphere_subset_closedBall hz)).trans hRG))
    (fun _ z hz => hHBound z (hSubset hz)) (fun _ => hCenter') (fun _ => hReference)
    (fun x hx => ⟨(), hCover x hx⟩)
  simpa only [Fintype.sum_unique] using h

end KacFiniteMomentLimitSet
