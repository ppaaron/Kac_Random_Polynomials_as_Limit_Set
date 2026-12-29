import KacLimitSet2611.KacGaussianMainC1

/-! Forward multiplication by integral powers of a sign preserves the
coefficient law and reflects the associated process for the negative sign. -/
open MeasureTheory Set

namespace KacLimitSet2611

theorem signedKacCoefficients_measurePreserving {σ : ℝ} (hσ : |σ|=1) :
    MeasurePreserving (signedKacCoefficients σ) gaussianCoefficientMeasure gaussianCoefficientMeasure := by
  rcases (abs_eq (show (0:ℝ)≤1 by norm_num)).mp hσ with rfl | rfl
  · have he : signedKacCoefficients 1=id := by
      funext ω k
      simp only [signedKacCoefficients,one_pow,one_mul,id_eq]
    rw [he]
    exact MeasurePreserving.id _
  · exact alternatingKacCoefficients_preserving

theorem ae_gaussianRegularProcess_signed {σ : ℝ} (hσ : |σ|=1) :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ t : ℝ,
      gaussianRegularProcess t (signedKacCoefficients σ ω)=gaussianRegularProcess (σ*t) ω := by
  filter_upwards [gaussianRegularProcess_powerSeries_ae,
    (signedKacCoefficients_measurePreserving hσ).quasiMeasurePreserving.ae
      gaussianRegularProcess_powerSeries_ae] with ω hω hs
  intro t
  rw [hs t,hω (σ*t)]
  rcases (abs_eq (show (0:ℝ)≤1 by norm_num)).mp hσ with rfl | rfl
  · simp only [one_mul,signedKacCoefficients,one_pow,gaussianPowerSeries]
  · simp only [neg_one_mul,Real.cosh_neg,Real.tanh_neg,gaussianPowerSeries]
    congr 1
    apply tsum_congr
    intro j
    rw [signedKacCoefficients,neg_pow]
    ring

end KacLimitSet2611
