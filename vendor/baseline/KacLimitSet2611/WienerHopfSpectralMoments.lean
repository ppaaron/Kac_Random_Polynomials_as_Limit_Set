import KacLimitSet2611.WienerHopfConvolution

/-! Exact spectral moments are actual convolution densities at zero.
All exponents are positive integers; the nonintegrable zeroth spectral power is excluded. -/

open MeasureTheory Set
open scoped FourierTransform

namespace KacLimitSet2611

theorem kacSpectralWeight_pow_le (n : ℕ) (t : ℝ) :
    kacSpectralWeight t^(n+1) ≤ kacSpectralWeight t := by
  have hh : kacSpectralWeight t^n ≤ 1 :=
    pow_le_one₀ (kacSpectralWeight_pos t).le (kacSpectralWeight_le_one t)
  rw [pow_succ]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (kacSpectralWeight_pos t).le

theorem integrable_kacSpectralWeight_pow (n : ℕ) :
    Integrable (fun t : ℝ => kacSpectralWeight t^(n+1)) := by
  apply integrable_kacSpectralWeight.mono' (continuous_kacSpectralWeight.pow _).aestronglyMeasurable
  exact ae_of_all _ (fun t => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (kacSpectralWeight_pos t).le _)] using
      kacSpectralWeight_pow_le n t)

noncomputable def whSpectralMoment (n : ℕ) : ℝ :=
  (1/(2*Real.pi)) * ∫ t : ℝ, kacSpectralWeight t^(n+1)

theorem whSpectralMoment_bounds (n : ℕ) : 0 ≤ whSpectralMoment n ∧ whSpectralMoment n ≤ 1/Real.pi := by
  have h0 := integral_nonneg (μ := volume) (f := fun t : ℝ => kacSpectralWeight t^(n+1))
    (fun t : ℝ => pow_nonneg (kacSpectralWeight_pos t).le (n+1))
  have h1 := integral_mono (integrable_kacSpectralWeight_pow n) integrable_kacSpectralWeight
    (kacSpectralWeight_pow_le n)
  rw [integral_kacSpectralWeight] at h1
  refine ⟨mul_nonneg (by positivity) h0, ?_⟩
  apply (mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1/(2*Real.pi) by positivity)).trans_eq
  field_simp

theorem whSpectralMoment_zero : whSpectralMoment 0 = 1/Real.pi := by
  simp only [whSpectralMoment, zero_add, pow_one, integral_kacSpectralWeight]
  field_simp

theorem integrable_fourier_whConvolutionDensity (n : ℕ) :
    Integrable (𝓕 (fun x : ℝ => (whConvolutionDensity n x : ℂ))) := by
  have hi := (integrable_kacSpectralWeight_pow n).comp_mul_left'
    (show 2*Real.pi ≠ 0 by positivity)
  convert hi.ofReal (𝕜 := ℂ) using 1
  funext t
  rw [fourier_whConvolutionDensity]
  exact (Complex.ofReal_pow _ _).symm

theorem whConvolutionDensity_fourier_inversion (n : ℕ) :
    𝓕⁻ (𝓕 (fun x : ℝ => (whConvolutionDensity n x : ℂ))) =
      fun x : ℝ => (whConvolutionDensity n x : ℂ) :=
  (Complex.continuous_ofReal.comp (continuous_whConvolutionDensity n)).fourierInv_fourier_eq
    (integrable_whConvolutionDensity n).ofReal (integrable_fourier_whConvolutionDensity n)

theorem whConvolutionDensity_zero_eq_spectralMoment (n : ℕ) :
    whConvolutionDensity n 0 = whSpectralMoment n := by
  have hh := congrFun (whConvolutionDensity_fourier_inversion n) 0
  rw [Real.fourierInv_eq'] at hh
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at hh
  simp_rw [fourier_whConvolutionDensity, ← Complex.ofReal_pow] at hh
  rw [integral_complex_ofReal] at hh
  have hr := Complex.ofReal_injective hh
  rw [Measure.integral_comp_mul_left (fun t : ℝ => kacSpectralWeight t^(n+1)) (2*Real.pi)] at hr
  rw [abs_of_pos (inv_pos.mpr (show 0 < 2*Real.pi by positivity)), smul_eq_mul] at hr
  simpa only [whSpectralMoment, one_div] using hr.symm

end KacLimitSet2611
