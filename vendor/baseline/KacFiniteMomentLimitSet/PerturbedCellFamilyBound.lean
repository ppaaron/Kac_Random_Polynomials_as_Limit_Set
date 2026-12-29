import KacFiniteMomentLimitSet.PerturbedIntervalMultiplicity
import KacFiniteMomentLimitSet.AnalyticRealRegularity
import KacFiniteMomentLimitSet.RealTubeCells

set_option autoImplicit false

open Set Metric Complex KacLimitSet2611 Finset

namespace KacFiniteMomentLimitSet

theorem perturbed_cell_family_log_bound {ι : Type*} [Fintype ι]
    {F H : ℂ → ℂ} {a b L R rG rA rH δ : ℝ} {s : ℕ}
    (hL : 0 < L) (hs : 0 < s) (hRadius : 2 * L < R)
    (hRG : R + L ≤ rG / 2) (hRA : R + L ≤ rA) (hRH : R + L ≤ rH)
    (hδ : δ ≤ 1) (left : ι → ℝ) (hLeft : ∀ i, left i ∈ Icc a b) (M : ι → ℝ) (hM : ∀ i, 0 ≤ M i)
    (hF : ∀ i, ∀ z : ℂ, ‖z - (left i : ℂ)‖ ≤ rA → AnalyticAt ℂ F z)
    (hFBound : ∀ i, ∀ z : ℂ, ‖z - (left i : ℂ)‖ ≤ rG / 2 → ‖F z‖ ≤ M i)
    (hH : AnalyticOnNhd ℂ H (closedRealTube a b rH))
    (hHBound : ∀ z ∈ closedRealTube a b rH, ‖H z‖ ≤ δ)
    (hCell : ∀ i, ∃ j : Fin s, 2 * δ < ‖F (gaussianShortCellGrid (left i) L s j : ℂ)‖)
    (hFirst : ∀ i, F (gaussianShortCellGrid (left i) L s ⟨0, hs⟩ : ℂ) ≠ 0) :
    (∀ i, RegularAnalyticRealInterval (F + H) (left i) (left i + L)) ∧
      (∑ i, (analyticRealIntervalMultiplicity (F + H) (left i) (left i + L) : ℝ)) ≤
        (∑ i, Real.log (2 * (1 + M i) / ‖F (gaussianShortCellGrid (left i) L s ⟨0, hs⟩ : ℂ)‖)) /
          Real.log (R / (2 * L)) := by
  classical
  choose j hj using fun i => exists_short_cell_maximum (fun x : ℝ => F (x : ℂ)) (left i) L hs
  let c (i : ι) : ℝ := gaussianShortCellGrid (left i) L s (j i)
  let η (i : ι) : ℝ := ‖F (gaussianShortCellGrid (left i) L s ⟨0, hs⟩ : ℂ)‖
  have hc (i : ι) : c i ∈ Icc (left i) (left i + L) := gaussianShortCellGrid_mem hL.le s (j i)
  have hSubset (i : ι) : closedBall (c i : ℂ) R ⊆ closedRealTube a b rH :=
    cell_disk_subset_closedRealTube hL.le (hLeft i) (hc i) hRH
  have hFAnalytic (i : ι) : AnalyticOnNhd ℂ F (closedBall (c i : ℂ) R) := by
    intro z hz
    exact hF i z ((disk_distance_from_cell_left hL.le (hc i) hz).trans hRA)
  have hHAnalytic (i : ι) : AnalyticOnNhd ℂ H (closedBall (c i : ℂ) R) := hH.mono (hSubset i)
  have hCenter (i : ι) : 2 * δ ≤ ‖F (c i : ℂ)‖ := by
    obtain ⟨j₀, hj₀⟩ := hCell i
    exact (hj₀.trans_le (hj i j₀)).le
  have hReference (i : ι) : η i ≤ ‖F (c i : ℂ)‖ := hj i ⟨0, hs⟩
  have hη (i : ι) : 0 < η i := norm_pos_iff.mpr (hFirst i)
  have hNonzero (i : ι) : (F + H) (c i : ℂ) ≠ 0 := by
    have hR : 0 < R := (by positivity : 0 < 2 * L).trans hRadius
    have hSmall := hHBound (c i : ℂ) (hSubset i (mem_closedBall_self hR.le))
    exact norm_pos_iff.mp ((half_pos (hη i)).trans_le
      (norm_add_lower_of_small_perturbation hSmall (hCenter i) (hReference i)))
  have hInner (i : ι) : AnalyticOnNhd ℂ (F + H) (closedBall (c i : ℂ) (2 * L)) :=
    ((hFAnalytic i).add (hHAnalytic i)).mono (closedBall_subset_closedBall hRadius.le)
  have hCover (i : ι) (x : ℝ) (hx : x ∈ Icc (left i) (left i + L)) :
      (x : ℂ) ∈ closedBall (c i : ℂ) (2 * L) :=
    mem_closedBall_iff_norm.mpr ((real_points_same_cell_distance hx (hc i)).trans (by linarith only [hL]))
  have hRegular (i : ι) : RegularAnalyticRealInterval (F + H) (left i) (left i + L) :=
    regular_analytic_real_interval_of_disk_cover (fun _ : Unit => (c i : ℂ)) (fun _ => 2 * L)
      (fun _ => by positivity) (fun _ => hInner i) (fun _ => hNonzero i) (fun x hx => ⟨(), hCover i x hx⟩)
  have hCount (i : ι) :
      (analyticRealIntervalMultiplicity (F + H) (left i) (left i + L) : ℝ) ≤
        Real.log (2 * (1 + M i) / η i) / Real.log (R / (2 * L)) := by
    have h := perturbed_interval_multiplicity_log_bound (fun _ : Unit => (c i : ℂ))
      (fun _ => M i) (fun _ => η i) (by positivity) hRadius (fun _ => hM i) hδ (fun _ => hη i)
      (fun _ => hFAnalytic i) (fun _ => hHAnalytic i)
      (fun _ z hz => hFBound i z ((disk_distance_from_cell_left hL.le (hc i) (sphere_subset_closedBall hz)).trans hRG))
      (fun _ z hz => hHBound z (hSubset i hz)) (fun _ => hCenter i) (fun _ => hReference i)
      (fun x hx => ⟨(), hCover i x hx⟩)
    simpa only [Fintype.sum_unique] using h
  refine ⟨hRegular, ?_⟩
  calc
    _ ≤ ∑ i, Real.log (2 * (1 + M i) / η i) / Real.log (R / (2 * L)) := sum_le_sum (fun i _ => hCount i)
    _ = _ := (sum_div _ _ _).symm

end KacFiniteMomentLimitSet
