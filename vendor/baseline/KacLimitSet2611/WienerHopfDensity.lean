import KacLimitSet2611.PressureNormalization

/-! The actual spatial Wiener--Hopf kernel rho(t)=sech(t)/pi.
This is distinct from its spectral symbol sech(pi*t/2). -/

open MeasureTheory Set

namespace KacLimitSet2611

noncomputable def whDensity (t : ℝ) : ℝ := (1/Real.pi) * (Real.cosh t)⁻¹

theorem whDensity_pos (t : ℝ) : 0 < whDensity t := by
  exact mul_pos (by positivity) (inv_pos.mpr (Real.cosh_pos t))

theorem whDensity_le (t : ℝ) : whDensity t ≤ 1/Real.pi := by
  have hh := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (Real.one_le_cosh t))
    (show 0 ≤ 1/Real.pi by positivity)
  simpa only [whDensity, mul_one] using hh

theorem whDensity_even (t : ℝ) : whDensity (-t) = whDensity t := by
  simp only [whDensity, Real.cosh_neg]

theorem whDensity_sub_comm (x y : ℝ) : whDensity (x-y) = whDensity (y-x) := by
  rw [← neg_sub y x, whDensity_even]

theorem continuous_whDensity : Continuous whDensity :=
  continuous_const.mul (Real.continuous_cosh.inv₀ (fun t => (Real.cosh_pos t).ne'))

theorem whDensity_exp_bound (t : ℝ) :
    whDensity t ≤ (2/Real.pi) * Real.exp (-|t|) := by
  have hh := mul_le_mul_of_nonneg_left (inv_cosh_le_exp_abs t)
    (show 0 ≤ 1/Real.pi by positivity)
  convert hh using 1
  ring

theorem integrable_whDensity : Integrable whDensity := by
  have hi := (integrable_exp_neg_abs_mul (c := 1) (by norm_num)).const_mul (2/Real.pi)
  apply hi.mono' continuous_whDensity.aestronglyMeasurable
  apply ae_of_all
  intro t
  simpa only [Real.norm_eq_abs, abs_of_pos (whDensity_pos t), one_mul] using whDensity_exp_bound t

theorem whDensity_eq_spectral (t : ℝ) :
    whDensity t = (1/Real.pi)*kacSpectralWeight ((2/Real.pi)*t) := by
  unfold whDensity kacSpectralWeight
  congr 3
  field_simp

theorem integral_whDensity : (∫ t : ℝ, whDensity t) = 1 := by
  simp_rw [whDensity_eq_spectral]
  rw [integral_const_mul, Measure.integral_comp_mul_left, integral_kacSpectralWeight]
  simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr (show 0 < 2/Real.pi by positivity))]
  field_simp

theorem integral_whDensity_sub (x : ℝ) : (∫ y : ℝ, whDensity (x-y)) = 1 := by
  rw [integral_sub_left_eq_self, integral_whDensity]

theorem whDensity_row_mass_le_one (x : ℝ) (A : Set ℝ) :
    (∫ y in A, whDensity (x-y)) ≤ 1 := by
  rw [← integral_whDensity_sub x]
  apply setIntegral_le_integral
  · exact integrable_whDensity.comp_sub_left x
  · exact ae_of_all _ (fun y => (whDensity_pos (x-y)).le)

end KacLimitSet2611
