import KacLimitSet2611.FourierLogistic
import KacLimitSet2611.WienerHopfDensity

/-! Exact Fourier identification with the manuscript's angular-frequency convention:
rho_hat(xi) = integral exp(-i*xi*x) rho(x) dx = sech(pi*xi/2). -/

open MeasureTheory Complex

namespace KacLimitSet2611

theorem two_cosh_mul_exp (x : ℝ) :
    2*Real.cosh x*Real.exp x = 1+Real.exp (2*x) := by
  rw [Real.cosh_eq, Real.exp_neg, show 2*x = x+x by ring, Real.exp_add]
  have hx := (Real.exp_pos x).ne'
  field_simp
  ring

theorem sin_fourier_beta_parameter (ξ : ℝ) :
    Complex.sin ((Real.pi : ℂ)*((1-Complex.I*(ξ : ℂ))/2)) =
      (Real.cosh (Real.pi*ξ/2) : ℂ) := by
  have he : (Real.pi : ℂ)*((1-Complex.I*(ξ : ℂ))/2) =
      (Real.pi : ℂ)/2 - ((Real.pi*ξ/2 : ℝ) : ℂ)*Complex.I := by push_cast; ring
  rw [he, Complex.sin_pi_div_two_sub, Complex.cos_mul_I, ← Complex.ofReal_cosh]

theorem sech_fourier_integrand_logistic (ξ x : ℝ) :
    Complex.exp (-Complex.I*(ξ : ℂ)*(x : ℂ))/(Real.cosh x : ℂ) =
      2 * (Complex.exp (((2*x : ℝ) : ℂ)*((1-Complex.I*(ξ : ℂ))/2)) /
        (1+Complex.exp ((2*x : ℝ) : ℂ))) := by
  have he : ((2*x : ℝ) : ℂ)*((1-Complex.I*(ξ : ℂ))/2) =
      (x : ℂ)+(-Complex.I*(ξ : ℂ)*(x : ℂ)) := by push_cast; ring
  have hd : (1+Complex.exp ((2*x : ℝ) : ℂ)) =
      2*(Real.cosh x : ℂ)*Complex.exp (x : ℂ) := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_exp]
    exact_mod_cast (two_cosh_mul_exp x).symm
  rw [he, Complex.exp_add, hd]
  have hc : (Real.cosh x : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos x).ne'
  field_simp

theorem integral_sech_fourier (ξ : ℝ) :
    (∫ x : ℝ, Complex.exp (-Complex.I*(ξ : ℂ)*(x : ℂ))/(Real.cosh x : ℂ)) =
      (Real.pi : ℂ)/(Real.cosh (Real.pi*ξ/2) : ℂ) := by
  let s : ℂ := (1-Complex.I*(ξ : ℂ))/2
  have hs0 : 0 < s.re := by norm_num [s]
  have hs1 : s.re < 1 := by norm_num [s]
  have hh := Measure.integral_comp_mul_left
    (fun x : ℝ => Complex.exp ((x : ℂ)*s)/(1+Complex.exp (x : ℂ))) 2
  rw [logistic_integral_eq_pi_div_sin s hs0 hs1, sin_fourier_beta_parameter] at hh
  simp_rw [sech_fourier_integrand_logistic]
  change (∫ x : ℝ, (2 : ℂ) • (Complex.exp (((2*x : ℝ) : ℂ)*s) /
    (1+Complex.exp ((2*x : ℝ) : ℂ)))) = _
  rw [integral_smul]
  change (2 : ℂ)*(∫ x : ℝ, Complex.exp (((2*x : ℝ) : ℂ)*s)/(1+Complex.exp ((2*x : ℝ) : ℂ))) = _
  rw [hh]
  change (2 : ℂ)*((|((2 : ℝ)⁻¹)| : ℝ) •
    ((Real.pi : ℂ)/(Real.cosh (Real.pi*ξ/2) : ℂ))) = _
  rw [two_mul]
  erw [← add_smul]
  norm_num

noncomputable def whAngularFourier (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-Complex.I*(ξ : ℂ)*(x : ℂ))*(whDensity x : ℂ)

theorem integrable_whFourierIntegrand (ξ : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (-Complex.I*(ξ : ℂ)*(x : ℂ))*(whDensity x : ℂ)) := by
  apply integrable_whDensity.mono'
  · exact ((by fun_prop : Continuous (fun x : ℝ =>
      Complex.exp (-Complex.I*(ξ : ℂ)*(x : ℂ)))).mul
        (Complex.continuous_ofReal.comp continuous_whDensity)).aestronglyMeasurable
  · exact ae_of_all _ (fun x => by
      simp [Complex.norm_exp, abs_of_pos (whDensity_pos x)])

theorem whAngularFourier_eq_spectral (ξ : ℝ) :
    whAngularFourier ξ = (kacSpectralWeight ξ : ℂ) := by
  unfold whAngularFourier
  have hp (x : ℝ) : Complex.exp (-Complex.I*(ξ : ℂ)*(x : ℂ))*(whDensity x : ℂ) =
      ((1/Real.pi : ℝ) : ℂ) *
        (Complex.exp (-Complex.I*(ξ : ℂ)*(x : ℂ))/(Real.cosh x : ℂ)) := by
    simp only [whDensity, Complex.ofReal_mul, Complex.ofReal_inv]
    ring
  simp_rw [hp]
  change (∫ x : ℝ, ((1/Real.pi : ℝ) : ℂ) •
    (Complex.exp (-Complex.I*(ξ : ℂ)*(x : ℂ))/(Real.cosh x : ℂ))) = _
  rw [integral_smul, integral_sech_fourier]
  change ((1/Real.pi : ℝ) : ℂ) *
    ((Real.pi : ℂ)/(Real.cosh (Real.pi*ξ/2) : ℂ)) = _
  simp only [kacSpectralWeight, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_one]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

end KacLimitSet2611
