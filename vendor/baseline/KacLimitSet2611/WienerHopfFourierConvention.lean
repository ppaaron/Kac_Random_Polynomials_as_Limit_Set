import KacLimitSet2611.WienerHopfFourier

/-! The exact conversion from angular frequency to Mathlib's 2*pi convention. -/

open MeasureTheory
open scoped FourierTransform

namespace KacLimitSet2611

theorem fourier_whDensity_eq_angular (t : ℝ) :
    𝓕 (fun x : ℝ => (whDensity x : ℂ)) t = whAngularFourier (2*Real.pi*t) := by
  rw [Real.fourier_real_eq_integral_exp_smul, whAngularFourier]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by
    simp only [smul_eq_mul]
    congr 2
    push_cast
    ring)

theorem fourier_whDensity (t : ℝ) :
    𝓕 (fun x : ℝ => (whDensity x : ℂ)) t = (kacSpectralWeight (2*Real.pi*t) : ℂ) := by
  rw [fourier_whDensity_eq_angular, whAngularFourier_eq_spectral]

theorem integrable_whDensity_fourier :
    Integrable (𝓕 (fun x : ℝ => (whDensity x : ℂ))) := by
  have hi := integrable_kacSpectralWeight.comp_mul_left'
    (show 2*Real.pi ≠ 0 by positivity)
  convert hi.ofReal (𝕜 := ℂ) using 1
  funext t
  rw [fourier_whDensity]
  congr 1

theorem whDensity_fourier_inversion :
    𝓕⁻ (𝓕 (fun x : ℝ => (whDensity x : ℂ))) = fun x : ℝ => (whDensity x : ℂ) :=
  (Complex.continuous_ofReal.comp continuous_whDensity).fourierInv_fourier_eq
    integrable_whDensity.ofReal integrable_whDensity_fourier

end KacLimitSet2611
