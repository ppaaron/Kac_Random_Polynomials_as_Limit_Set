import KacLimitSet2611.PressureKernel

/-! Differentiation of the concrete pressure integral, including at theta = 0.
An integrable exponential envelope justifies differentiation under the integral. -/

open MeasureTheory Filter Set
open scoped Topology

namespace KacLimitSet2611

noncomputable def kacPressureDensity (θ t : ℝ) : ℝ :=
  2 * Real.exp (2*θ) * kacSpectralWeight t /
    (1 + (Real.exp (2*θ)-1) * kacSpectralWeight t)

theorem kacPressure_denominator_pos (θ t : ℝ) :
    0 < 1 + (Real.exp (2*θ)-1) * kacSpectralWeight t := by
  have hw := kacSpectralWeight_le_one t
  have hp := mul_pos (Real.exp_pos (2*θ)) (kacSpectralWeight_pos t)
  nlinarith

theorem continuous_kacPressureIntegrand_all (θ : ℝ) :
    Continuous (kacPressureIntegrand θ) := by
  exact (continuous_const.add (continuous_const.mul continuous_kacSpectralWeight)).log
    (fun t => (kacPressure_denominator_pos θ t).ne')

theorem continuous_kacPressureDensity (θ : ℝ) :
    Continuous (kacPressureDensity θ) := by
  exact (continuous_const.mul continuous_kacSpectralWeight).div
    (continuous_const.add (continuous_const.mul continuous_kacSpectralWeight))
    (fun t => (kacPressure_denominator_pos θ t).ne')

theorem hasDerivAt_kacPressureIntegrand (θ t : ℝ) :
    HasDerivAt (fun s => kacPressureIntegrand s t) (kacPressureDensity θ t) θ := by
  have he := ((hasDerivAt_id θ).const_mul 2).exp
  have hd := (((he.sub_const 1).mul_const (kacSpectralWeight t)).const_add 1).log
    (kacPressure_denominator_pos θ t).ne'
  convert hd using 1
  simp [kacPressureDensity, mul_comm]

theorem kacPressureDensity_pos (θ t : ℝ) : 0 < kacPressureDensity θ t := by
  unfold kacPressureDensity
  exact div_pos (mul_pos (mul_pos (by norm_num) (Real.exp_pos _))
    (kacSpectralWeight_pos t)) (kacPressure_denominator_pos θ t)

/-- A fixed neighborhood crossing zero is allowed, so the derivative at zero is genuine. -/
theorem kacPressureDensity_bound {θ s : ℝ} (hslo : -1 ≤ s) (hshi : s ≤ θ+1) (t : ℝ) :
    ‖kacPressureDensity s t‖ ≤
      (2 * Real.exp (2*(θ+1)) / Real.exp (-2)) * kacSpectralWeight t := by
  have hw := kacSpectralWeight_le_one t
  have hw0 := (kacSpectralWeight_pos t).le
  have helo : Real.exp (-2) ≤ Real.exp (2*s) := Real.exp_le_exp.mpr (by linarith)
  have heone : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hd : Real.exp (-2) ≤ 1 + (Real.exp (2*s)-1)*kacSpectralWeight t := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr heone),
      mul_nonneg (sub_nonneg.mpr helo) hw0]
  have hehi : Real.exp (2*s) ≤ Real.exp (2*(θ+1)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.norm_eq_abs, abs_of_pos (kacPressureDensity_pos s t)]
  unfold kacPressureDensity
  calc
    _ ≤ (2 * Real.exp (2*(θ+1))*kacSpectralWeight t) / Real.exp (-2) :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith : 2*Real.exp (2*s) ≤
          2*Real.exp (2*(θ+1))) hw0) (Real.exp_pos _) hd
    _ = _ := by ring

theorem hasDerivAt_kacPressure {θ : ℝ} (hθ : 0 ≤ θ) :
    HasDerivAt kacPressure
      ((1/(4*Real.pi)) * ∫ t : ℝ, kacPressureDensity θ t) θ := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := kacPressureIntegrand) (F' := kacPressureDensity)
    (s := Ioo (-1) (θ+1)) (bound := fun t =>
      (2 * Real.exp (2*(θ+1)) / Real.exp (-2)) * kacSpectralWeight t)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall (fun s => (continuous_kacPressureIntegrand_all s).aestronglyMeasurable))
    (integrable_kacPressureIntegrand hθ)
    (continuous_kacPressureDensity θ).aestronglyMeasurable
    (ae_of_all _ (fun t s hs => kacPressureDensity_bound hs.1.le hs.2.le t))
    (integrable_kacSpectralWeight.const_mul _)
    (ae_of_all _ (fun t s _ => hasDerivAt_kacPressureIntegrand s t))
  exact h.2.const_mul _

theorem integrable_kacPressureDensity (θ : ℝ) : Integrable (kacPressureDensity θ) := by
  by_cases hθ : -1 ≤ θ
  · apply (integrable_kacSpectralWeight.const_mul
      (2 * Real.exp (2*(θ+1)) / Real.exp (-2))).mono'
      (continuous_kacPressureDensity θ).aestronglyMeasurable
    exact ae_of_all _ (fun t => kacPressureDensity_bound hθ (by linarith) t)
  · have hθ0 : θ ≤ 0 := by linarith
    have he : Real.exp (2*θ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    apply (integrable_kacSpectralWeight.const_mul 2).mono'
      (continuous_kacPressureDensity θ).aestronglyMeasurable
    apply ae_of_all
    intro t
    rw [Real.norm_eq_abs, abs_of_pos (kacPressureDensity_pos θ t)]
    have hd : Real.exp (2*θ) ≤ 1 + (Real.exp (2*θ)-1)*kacSpectralWeight t := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (kacSpectralWeight_le_one t))
        (sub_nonneg.mpr he)]
    unfold kacPressureDensity
    apply (div_le_iff₀ (kacPressure_denominator_pos θ t)).mpr
    nlinarith [mul_nonneg (kacSpectralWeight_pos t).le (sub_nonneg.mpr hd)]

theorem deriv_kacPressure {θ : ℝ} (hθ : 0 ≤ θ) :
    deriv kacPressure θ = (1/(4*Real.pi)) * ∫ t : ℝ, kacPressureDensity θ t :=
  (hasDerivAt_kacPressure hθ).deriv

theorem kacPressureDensity_zero (t : ℝ) :
    kacPressureDensity 0 t = 2*kacSpectralWeight t := by
  simp [kacPressureDensity]

/-- The remaining numerical evaluation of the initial slope is the integral of sech. -/
theorem deriv_kacPressure_zero :
    deriv kacPressure 0 = (1/(2*Real.pi)) * ∫ t : ℝ, kacSpectralWeight t := by
  rw [deriv_kacPressure (by norm_num), show kacPressureDensity 0 =
    (fun t => 2*kacSpectralWeight t) from funext kacPressureDensity_zero, integral_const_mul]
  ring

theorem continuousOn_kacPressure : ContinuousOn kacPressure (Ici 0) := by
  intro θ hθ
  exact (hasDerivAt_kacPressure hθ).continuousAt.continuousWithinAt

end KacLimitSet2611
