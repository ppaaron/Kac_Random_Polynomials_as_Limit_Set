import KacLimitSet2611.GaussianHammersley
import KacLimitSet2611.GaussianFactorialMomentWindow

/-! Window factorial moments and the actual generating function with normalized Hammersley coefficients. -/

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal

namespace KacLimitSet2611

theorem gaussian_count_product_lintegral_eq_hammersley_halfOpen {k : ℕ} (a b : Fin k → ℝ)
    (L : ℝ) (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i) (hb : ∀ i, b i ≤ L)
    (hsep : Pairwise (fun i j => Disjoint (Ico (a i) (b i)) (Ico (a j) (b j)))) :
    (∫⁻ ω, ∏ i, (gaussianIntervalZeroCount (a i) (b i) ω : ℝ≥0∞) ∂gaussianCoefficientMeasure) =
      ∫⁻ u in halfOpenRectangle a b, ENNReal.ofReal (gaussianHammersleyIntensity u) := by
  simpa only [gaussianSignChangeIntensity_eq_hammersleyIntensity] using
    gaussian_count_product_lintegral_eq_intensity_halfOpen a b L ha hab hb hsep

theorem integrableOn_gaussianHammersleyIntensity_closedWindow {L : ℝ} (hL : 0 < L) (k : ℕ) :
    IntegrableOn gaussianHammersleyIntensity (Icc (0 : Fin k → ℝ) (fun _ => L)) volume := by
  have he : (gaussianSignChangeIntensity : (Fin k → ℝ) → ℝ) = gaussianHammersleyIntensity :=
    funext gaussianSignChangeIntensity_eq_hammersleyIntensity
  simpa only [he] using integrableOn_gaussianSignChangeIntensity_closedWindow hL k

theorem gaussian_factorialMoment_eq_hammersleyIntensity {L : ℝ} (hL : 0 < L) (k : ℕ) :
    (∫ ω, ((gaussianIntervalZeroCount 0 L ω).descFactorial k : ℝ) ∂gaussianCoefficientMeasure) =
      ∫ u in Icc (0 : Fin k → ℝ) (fun _ => L), gaussianHammersleyIntensity u := by
  simpa only [gaussianSignChangeIntensity_eq_hammersleyIntensity] using
    gaussian_factorialMoment_eq_intensity_closedWindow hL k

theorem gaussianZeroCount_mgf_hasSum_hammersleyIntensity {L : ℝ} (hL : 0 < L) (θ : ℝ) :
    HasSum (fun k : ℕ => (Real.exp θ-1)^k *
      ((∫ u in Icc (0 : Fin k → ℝ) (fun _ => L), gaussianHammersleyIntensity u) / (k.factorial : ℝ)))
      (mgf (gaussianZeroCount L) gaussianCoefficientMeasure θ) := by
  simpa only [gaussianSignChangeIntensity_eq_hammersleyIntensity] using
    gaussianZeroCount_mgf_hasSum_intensity_closedWindow hL θ

theorem gaussianPowerSeriesZeroCount_mgf_hasSum_hammersleyIntensity {L : ℝ} (hL : 0 < L) (θ : ℝ) :
    HasSum (fun k : ℕ => (Real.exp θ-1)^k *
      ((∫ u in Icc (0 : Fin k → ℝ) (fun _ => L), gaussianHammersleyIntensity u) / (k.factorial : ℝ)))
      (mgf (fun ω => ({x | x ∈ Icc 0 (Real.tanh L) ∧ gaussianPowerSeries ω x = 0}.ncard : ℝ))
        gaussianCoefficientMeasure θ) := by
  simpa only [gaussianSignChangeIntensity_eq_hammersleyIntensity] using
    gaussianPowerSeriesZeroCount_mgf_hasSum_intensity hL θ

end KacLimitSet2611
