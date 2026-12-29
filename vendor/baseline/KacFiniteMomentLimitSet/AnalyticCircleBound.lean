import Mathlib

set_option autoImplicit false

open Complex MeasureTheory Metric Set Real

namespace KacFiniteMomentLimitSet

theorem norm_circle_average_le (f : ℂ → ℂ) (c : ℂ) (R : ℝ) :
    ‖Real.circleAverage f c R‖ ≤ Real.circleAverage (fun z => ‖f z‖) c R := by
  simp only [Real.circleAverage, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr Real.two_pi_pos), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le) (inv_pos.mpr Real.two_pi_pos).le

theorem cauchy_circle_average_representation {f : ℂ → ℂ} {c w : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : DiffContOnCl ℂ f (ball c R)) (hw : w ∈ ball c R) :
    f w = Real.circleAverage (fun z => ((z - c) * (z - w)⁻¹) • f z) c R := by
  rw [Real.circleAverage_eq_circleIntegral hR.ne']
  rw [← hf.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw]
  congr 1
  apply circleIntegral.integral_congr hR.le
  intro z hz
  have hNorm : ‖z - c‖ = R := mem_sphere_iff_norm.mp hz
  have hzc : z - c ≠ 0 := by intro h; rw [h, norm_zero] at hNorm; linarith only [hNorm, hR]
  dsimp only
  rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hzc, one_mul]

theorem analytic_half_disk_norm_le_circle_average {f : ℂ → ℂ} {c w : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : DiffContOnCl ℂ f (ball c R)) (hw : ‖w - c‖ ≤ R / 2) :
    ‖f w‖ ≤ 2 * Real.circleAverage (fun z => ‖f z‖) c R := by
  have hwBall : w ∈ ball c R := mem_ball_iff_norm.mpr (hw.trans_lt (by linarith only [hR]))
  have hDen (z : ℂ) (hz : z ∈ sphere c R) : R / 2 ≤ ‖z - w‖ := by
    have hNorm : ‖z - c‖ = R := mem_sphere_iff_norm.mp hz
    have hTriangle : ‖z - c‖ ≤ ‖z - w‖ + ‖w - c‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (z - w) (w - c)
    linarith only [hNorm, hTriangle, hw]
  have hNe (z : ℂ) (hz : z ∈ sphere c R) : z - w ≠ 0 :=
    norm_pos_iff.mp ((by linarith only [hR] : 0 < R / 2).trans_le (hDen z hz))
  have hCont : ContinuousOn f (closedBall c R) := by
    simpa only [closure_ball c hR.ne'] using hf.continuousOn
  have hSphere := hCont.mono sphere_subset_closedBall
  let K : ℂ → ℂ := fun z => ((z - c) * (z - w)⁻¹) • f z
  have hK : ContinuousOn K (sphere c R) :=
    ((continuousOn_id.sub continuousOn_const).mul
      ((continuousOn_id.sub continuousOn_const).inv₀ hNe)).smul hSphere
  have hTwo : ContinuousOn (fun z => 2 * ‖f z‖) (sphere c R) := continuousOn_const.mul hSphere.norm
  have hPoint (z : ℂ) (hz : z ∈ sphere c R) : ‖K z‖ ≤ 2 * ‖f z‖ := by
    have hNorm : ‖z - c‖ = R := mem_sphere_iff_norm.mp hz
    have hPositive : 0 < ‖z - w‖ := norm_pos_iff.mpr (hNe z hz)
    have hRatio : R / ‖z - w‖ ≤ 2 := (div_le_iff₀ hPositive).mpr (by linarith only [hDen z hz])
    dsimp only [K]
    rw [norm_smul, norm_mul, norm_inv, hNorm, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hRatio (norm_nonneg _)
  have hAverage := Real.circleAverage_mono (hK.norm.circleIntegrable hR.le)
    (hTwo.circleIntegrable hR.le) (fun z hz => hPoint z (by simpa only [abs_of_pos hR] using hz))
  have hConst : Real.circleAverage (fun z => 2 * ‖f z‖) c R = 2 * Real.circleAverage (fun z => ‖f z‖) c R := by
    simpa only [smul_eq_mul] using Real.circleAverage_fun_smul
      (a := (2 : ℝ)) (f := fun z => ‖f z‖) (c := c) (R := R)
  rw [hConst] at hAverage
  rw [cauchy_circle_average_representation hR hf hwBall]
  exact (norm_circle_average_le K c R).trans hAverage

theorem circle_average_exp_jensen {h : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hCont : ContinuousOn h (sphere c |R|)) :
    Real.exp (Real.circleAverage h c R) ≤ Real.circleAverage (fun z => Real.exp (h z)) c R := by
  have hComp : Continuous (fun θ : ℝ => h (circleMap c R θ)) :=
    hCont.comp_continuous (continuous_circleMap c R) (circleMap_mem_sphere' c R)
  letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (uIoc 0 (2 * Real.pi))) :=
    ⟨by simp only [Measure.restrict_apply_univ, uIoc_of_le Real.two_pi_pos.le, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  letI : NeZero ((volume : Measure ℝ) (uIoc 0 (2 * Real.pi))) := ⟨by
    rw [uIoc_of_le Real.two_pi_pos.le, Real.volume_Ioc, sub_zero]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr Real.two_pi_pos)⟩
  rw [Real.circleAverage_eq_intervalAverage, Real.circleAverage_eq_intervalAverage]
  exact convexOn_exp.map_average_le Real.continuous_exp.continuousOn isClosed_univ
    (by simp) hComp.integrableOn_uIoc (Real.continuous_exp.comp hComp).integrableOn_uIoc

end KacFiniteMomentLimitSet
