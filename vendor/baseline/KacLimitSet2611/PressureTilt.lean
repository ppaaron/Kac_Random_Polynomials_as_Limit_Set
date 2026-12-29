import KacLimitSet2611.PressureConvex
import KacLimitSet2611.PressureGrowth

/-! Existence and uniqueness of the positive exponential tilt for every
level strictly above 1/pi. This proves the analytic tilt statement for the
actual pressure, rather than taking it as an input to a probability theorem. -/

open MeasureTheory Filter Set
open scoped Topology

namespace KacLimitSet2611

theorem continuousOn_deriv_kacPressure : ContinuousOn (deriv kacPressure) (Ici 0) := by
  have hcont : ContinuousOn (fun s => (1/(4*Real.pi))*∫ t : ℝ, kacPressureDensity s t)
      (Ici 0) := by
    intro θ hθ
    change 0 ≤ θ at hθ
    have hc : ContinuousAt (fun s => ∫ t : ℝ, kacPressureDensity s t) θ := by
      apply continuousAt_of_dominated
        (bound := fun t => (2*Real.exp (2*(θ+1))/Real.exp (-2))*kacSpectralWeight t)
      · exact Eventually.of_forall (fun s => (continuous_kacPressureDensity s).aestronglyMeasurable)
      · filter_upwards [Ioo_mem_nhds (show -1 < θ by linarith [hθ])
          (show θ < θ+1 by linarith)] with s hs
        exact ae_of_all _ (fun t => kacPressureDensity_bound hs.1.le hs.2.le t)
      · exact integrable_kacSpectralWeight.const_mul _
      · exact ae_of_all _ (fun t => (hasDerivAt_kacPressureDensity θ t).continuousAt)
    exact (hc.const_mul _).continuousWithinAt
  exact hcont.congr (fun θ hθ => deriv_kacPressure hθ)

theorem strictMonoOn_deriv_kacPressure : StrictMonoOn (deriv kacPressure) (Ici 0) :=
  strictConvexOn_kacPressure.strictMonoOn_deriv
    (fun _ hθ => (hasDerivAt_kacPressure hθ).differentiableAt)

theorem deriv_kacPressure_lower {θ : ℝ} (hθ : 0 < θ) :
    θ/Real.pi^2 ≤ deriv kacPressure θ := by
  have hs := strictConvexOn_kacPressure.convexOn.slope_le_deriv
    (show (0:ℝ) ∈ Ici 0 by simp) (show θ ∈ Ici 0 from hθ.le) hθ
    (hasDerivAt_kacPressure hθ.le).differentiableAt
  simp only [slope_def_field, kacPressure_zero, sub_zero] at hs
  calc
    θ/Real.pi^2 = (θ^2/Real.pi^2)/θ := by field_simp
    _ ≤ kacPressure θ/θ := div_le_div_of_nonneg_right (kacPressure_quadratic_lower hθ.le) hθ.le
    _ ≤ deriv kacPressure θ := hs

theorem tendsto_deriv_kacPressure_atTop : Tendsto (deriv kacPressure) atTop atTop := by
  apply tendsto_atTop_mono' atTop
    (f₁ := fun θ : ℝ => θ/Real.pi^2)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with θ hθ
    exact deriv_kacPressure_lower hθ
  · exact tendsto_id.atTop_div_const (sq_pos_of_pos Real.pi_pos)

theorem existsUnique_positive_tilt {a : ℝ} (ha : 1/Real.pi < a) :
    ∃! θ : ℝ, 0 < θ ∧ deriv kacPressure θ = a := by
  obtain ⟨R, hR, hRa⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (tendsto_deriv_kacPressure_atTop.eventually (eventually_ge_atTop a))).exists
  have hmem : a ∈ Icc (deriv kacPressure 0) (deriv kacPressure R) :=
    ⟨by simpa only [deriv_kacPressure_zero_eq] using ha.le, hRa⟩
  obtain ⟨θ, hθ, heq⟩ := intermediate_value_Icc hR.le
    (continuousOn_deriv_kacPressure.mono (fun _ hx => hx.1)) hmem
  have hpos : 0 < θ := by
    by_contra hn
    have hz : θ = 0 := le_antisymm (le_of_not_gt hn) hθ.1
    rw [hz, deriv_kacPressure_zero_eq] at heq
    linarith
  refine ⟨θ, ⟨hpos, heq⟩, ?_⟩
  intro η hη
  exact strictMonoOn_deriv_kacPressure.injOn hη.1.le hpos.le (hη.2.trans heq.symm)

theorem tilt_maximizes_kacRate {a θ η : ℝ} (hθ : 0 ≤ θ) (hη : 0 ≤ η)
    (htilt : deriv kacPressure θ = a) :
    a*η-kacPressure η ≤ a*θ-kacPressure θ := by
  rcases lt_trichotomy η θ with hlt | heq | hgt
  · have hs := strictConvexOn_kacPressure.convexOn.slope_le_deriv hη hθ hlt
      (hasDerivAt_kacPressure hθ).differentiableAt
    rw [slope_def_field, htilt] at hs
    have hh := (div_le_iff₀ (sub_pos.mpr hlt)).mp hs
    nlinarith
  · subst η
    rfl
  · have hs := strictConvexOn_kacPressure.convexOn.deriv_le_slope hθ hη hgt
      (hasDerivAt_kacPressure hθ).differentiableAt
    rw [slope_def_field, htilt] at hs
    have hh := (le_div_iff₀ (sub_pos.mpr hgt)).mp hs
    nlinarith

theorem kacUpperRate_eq_tilt {a θ : ℝ} (hθ : 0 ≤ θ) (htilt : deriv kacPressure θ = a) :
    kacUpperRate a = ENNReal.ofReal (a*θ-kacPressure θ) := by
  apply le_antisymm
  · apply iSup_le
    intro η
    apply iSup_le
    intro hη
    exact ENNReal.ofReal_le_ofReal (tilt_maximizes_kacRate hθ hη htilt)
  · exact le_iSup_of_le θ (le_iSup_of_le hθ le_rfl)

theorem positive_tilt_rate {a θ : ℝ} (hθ : 0 < θ) (htilt : deriv kacPressure θ = a) :
    0 < a*θ-kacPressure θ := by
  have hs := strictConvexOn_kacPressure.slope_lt_deriv
    (show (0:ℝ) ∈ Ici 0 by simp) hθ.le hθ (hasDerivAt_kacPressure hθ.le).differentiableAt
  rw [slope_def_field, kacPressure_zero, sub_zero, sub_zero, htilt] at hs
  have hh := (div_lt_iff₀ hθ).mp hs
  linarith

end KacLimitSet2611
