import Mathlib

set_option autoImplicit false

open Complex Metric Set MeromorphicOn

namespace KacFiniteMomentLimitSet

theorem norm_add_lower_of_small_perturbation {x y : ℂ} {δ η : ℝ}
    (hy : ‖y‖ ≤ δ) (hCenter : 2 * δ ≤ ‖x‖) (hReference : η ≤ ‖x‖) :
    η / 2 ≤ ‖x + y‖ := by
  have hTriangle : ‖x‖ ≤ ‖x + y‖ + ‖y‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (x + y) y
  linarith only [hy, hTriangle, hCenter, hReference]

theorem perturbed_disk_jensen_bound {F H : ℂ → ℂ} {c : ℂ} {r R M δ η : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 0 ≤ M) (hδ : δ ≤ 1) (hη : 0 < η)
    (hF : AnalyticOnNhd ℂ F (closedBall c R)) (hH : AnalyticOnNhd ℂ H (closedBall c R))
    (hFBound : ∀ z ∈ sphere c R, ‖F z‖ ≤ M)
    (hHBound : ∀ z ∈ closedBall c R, ‖H z‖ ≤ δ)
    (hCenter : 2 * δ ≤ ‖F c‖) (hReference : η ≤ ‖F c‖) :
    (((∑ᶠ z : ℂ, divisor (F + H) (closedBall c r) z) : ℤ) : ℝ) ≤
      Real.log (2 * (1 + M) / η) / Real.log (R / r) := by
  have hR : 0 < R := hr.trans hrR
  have hHCenter : ‖H c‖ ≤ δ := hHBound c (mem_closedBall_self hR.le)
  have hLower : η / 2 ≤ ‖(F + H) c‖ := by
    change η / 2 ≤ ‖F c + H c‖
    exact norm_add_lower_of_small_perturbation hHCenter hCenter hReference
  have hPositive : 0 < ‖(F + H) c‖ := (div_pos hη (by norm_num)).trans_le hLower
  have hDomain : AnalyticOnNhd ℂ (F + H) (closedBall c |R|) := by
    rw [abs_of_pos hR]
    exact hF.add hH
  have hBound : ∀ z ∈ sphere c |R|, ‖(F + H) z‖ ≤ M + 1 := by
    intro z hz
    rw [abs_of_pos hR] at hz
    have h₁ := hFBound z hz
    have h₂ := hHBound z (sphere_subset_closedBall hz)
    exact (norm_add_le (F z) (H z)).trans (by linarith only [h₁, h₂, hδ])
  have hJensen := hDomain.sum_divisor_le (r := r) (R := R) (M := M + 1)
    (by simpa only [abs_of_pos hr] using hr)
    (by simpa only [abs_of_pos hr, abs_of_pos hR] using hrR)
    (by linarith only [hM]) (norm_pos_iff.mp hPositive) hBound
  have hRadius : closedBall c |r| = closedBall c r := by rw [abs_of_pos hr]
  rw [hRadius] at hJensen
  have hInv : ‖(F + H) c‖⁻¹ ≤ (η / 2)⁻¹ := inv_anti₀ (div_pos hη (by norm_num)) hLower
  have hRatio : (M + 1) / ‖(F + H) c‖ ≤ 2 * (1 + M) / η := by
    calc
      _ = (M + 1) * ‖(F + H) c‖⁻¹ := div_eq_mul_inv _ _
      _ ≤ (M + 1) * (η / 2)⁻¹ := mul_le_mul_of_nonneg_left hInv (by linarith only [hM])
      _ = _ := by field_simp; ring
  have hLog := Real.log_le_log (div_pos (by linarith only [hM] : 0 < M + 1) hPositive) hRatio
  have hLogDen : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr).mpr hrR)
  exact hJensen.trans (div_le_div_of_nonneg_right hLog hLogDen.le)

end KacFiniteMomentLimitSet
