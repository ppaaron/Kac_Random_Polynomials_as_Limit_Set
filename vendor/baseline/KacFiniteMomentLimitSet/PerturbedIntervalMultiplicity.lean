import KacFiniteMomentLimitSet.PerturbedDiskJensen
import KacFiniteMomentLimitSet.AnalyticRealMultiplicityCover

set_option autoImplicit false

open Complex Metric Set MeromorphicOn Finset

namespace KacFiniteMomentLimitSet

theorem perturbed_interval_multiplicity_log_bound {ι : Type*} [Fintype ι]
    {F H : ℂ → ℂ} {a b r R δ : ℝ} (c : ι → ℂ) (M η : ι → ℝ)
    (hr : 0 < r) (hrR : r < R) (hM : ∀ i, 0 ≤ M i) (hδ : δ ≤ 1) (hη : ∀ i, 0 < η i)
    (hF : ∀ i, AnalyticOnNhd ℂ F (closedBall (c i) R))
    (hH : ∀ i, AnalyticOnNhd ℂ H (closedBall (c i) R))
    (hFBound : ∀ i z, z ∈ sphere (c i) R → ‖F z‖ ≤ M i)
    (hHBound : ∀ i z, z ∈ closedBall (c i) R → ‖H z‖ ≤ δ)
    (hCenter : ∀ i, 2 * δ ≤ ‖F (c i)‖) (hReference : ∀ i, η i ≤ ‖F (c i)‖)
    (hCover : ∀ x ∈ Icc a b, ∃ i, (x : ℂ) ∈ closedBall (c i) r) :
    (analyticRealIntervalMultiplicity (F + H) a b : ℝ) ≤
      (∑ i, Real.log (2 * (1 + M i) / η i)) / Real.log (R / r) := by
  have hR : 0 < R := hr.trans hrR
  have hNonzero (i : ι) : (F + H) (c i) ≠ 0 := by
    have hSmall := hHBound i (c i) (mem_closedBall_self hR.le)
    have hLower := norm_add_lower_of_small_perturbation hSmall (hCenter i) (hReference i)
    exact norm_pos_iff.mp ((div_pos (hη i) (by norm_num)).trans_le hLower)
  have hAnalytic (i : ι) : AnalyticOnNhd ℂ (F + H) (closedBall (c i) r) :=
    ((hF i).add (hH i)).mono (closedBall_subset_closedBall hrR.le)
  have hCount := analyticRealIntervalMultiplicity_le_disk_cover c (fun _ => r) (fun _ => hr.le)
    hAnalytic hNonzero hCover
  calc
    _ ≤ ∑ i, (((∑ᶠ z : ℂ, divisor (F + H) (closedBall (c i) r) z) : ℤ) : ℝ) := hCount
    _ ≤ ∑ i, Real.log (2 * (1 + M i) / η i) / Real.log (R / r) := by
      apply sum_le_sum
      intro i _
      exact perturbed_disk_jensen_bound hr hrR (hM i) hδ (hη i) (hF i) (hH i)
        (hFBound i) (hHBound i) (hCenter i) (hReference i)
    _ = _ := (sum_div _ _ _).symm

end KacFiniteMomentLimitSet
