import KacFiniteMomentLimitSet.GaussianSpectralDensity

set_option autoImplicit false

open MeasureTheory KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem gaussianSpectralFourier_integrable (t : ℝ) :
    Integrable (fun freq : ℝ => Complex.exp (Complex.I * ((freq * t : ℝ) : ℂ)) * (gaussianSpectralDensity freq : ℂ)) := by
  have hContinuous : Continuous (fun freq : ℝ => Complex.exp (Complex.I * ((freq * t : ℝ) : ℂ)) * (gaussianSpectralDensity freq : ℂ)) :=
    (by fun_prop : Continuous (fun freq : ℝ => Complex.exp (Complex.I * ((freq * t : ℝ) : ℂ)))).mul
      (Complex.continuous_ofReal.comp gaussianSpectralDensity_continuous)
  apply gaussianSpectralDensity_integrable.mono' hContinuous.aestronglyMeasurable
  apply ae_of_all
  intro freq
  simp [norm_mul, Complex.norm_exp, abs_of_pos (gaussianSpectralDensity_positive freq)]

set_option backward.isDefEq.respectTransparency false in
theorem gaussianSpectralFourier_eq_sech (t : ℝ) :
    (∫ freq : ℝ, Complex.exp (Complex.I * ((freq * t : ℝ) : ℂ)) * (gaussianSpectralDensity freq : ℂ)) =
      ((Real.cosh t)⁻¹ : ℝ) := by
  let f : ℝ → ℂ := fun freq => Complex.exp (Complex.I * ((freq * t : ℝ) : ℂ)) / (Real.cosh (Real.pi * freq / 2) : ℂ)
  have hPoint (x : ℝ) : f ((2 / Real.pi) * x) =
      Complex.exp (-Complex.I * ((-2 * t / Real.pi : ℝ) : ℂ) * (x : ℂ)) / (Real.cosh x : ℂ) := by
    have hDen : Real.pi * ((2 / Real.pi) * x) / 2 = x := by field_simp
    have hExponent : Complex.I * ((((2 / Real.pi) * x) * t : ℝ) : ℂ) =
        -Complex.I * ((-2 * t / Real.pi : ℝ) : ℂ) * (x : ℂ) := by
      push_cast
      ring
    dsimp only [f]
    rw [hDen, hExponent]
  have hScale := Measure.integral_comp_mul_left f (2 / Real.pi)
  simp_rw [hPoint] at hScale
  rw [integral_sech_fourier] at hScale
  have hParameter : Real.pi * (-2 * t / Real.pi) / 2 = -t := by field_simp
  have hAbs : |((2 / Real.pi : ℝ)⁻¹)| = Real.pi / 2 := by
    rw [inv_div, abs_of_pos (div_pos Real.pi_pos (by norm_num))]
  rw [hParameter, Real.cosh_neg, hAbs] at hScale
  rw [Complex.real_smul] at hScale
  have hHalf : ((Real.pi / 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 2)).ne'
  have hIntegral : (∫ freq : ℝ, f freq) = (2 : ℂ) / (Real.cosh t : ℂ) := by
    apply mul_left_cancel₀ hHalf
    calc
      ((Real.pi / 2 : ℝ) : ℂ) * (∫ freq : ℝ, f freq) = (Real.pi : ℂ) / (Real.cosh t : ℂ) := hScale.symm
      _ = ((Real.pi / 2 : ℝ) : ℂ) * ((2 : ℂ) / (Real.cosh t : ℂ)) := by push_cast; ring
  have hDensity (freq : ℝ) :
      Complex.exp (Complex.I * ((freq * t : ℝ) : ℂ)) * (gaussianSpectralDensity freq : ℂ) = (1 / 2 : ℂ) * f freq := by
    simp only [gaussianSpectralDensity, kacSpectralWeight, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_inv, Complex.ofReal_one, Complex.ofReal_ofNat, f]
    ring
  simp_rw [hDensity]
  rw [integral_const_mul, hIntegral, Complex.ofReal_inv]
  ring

end KacFiniteMomentLimitSet
