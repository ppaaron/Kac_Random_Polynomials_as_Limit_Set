import KacLimitSet2611.GaussianFactorialMoment

/-! Closed-window correlation integrals and the original Gaussian power series. -/

open MeasureTheory Filter Set ProbabilityTheory
open scoped BigOperators

namespace KacLimitSet2611

private theorem intensity_indicator_offDiagonal_eq (L : ℝ) (k : ℕ) :
    (gaussianOffDiagonalWindow L k).indicator gaussianSignChangeIntensity =
      (halfOpenRectangle (0 : Fin k → ℝ) (fun _ => L)).indicator gaussianSignChangeIntensity := by
  classical
  funext u
  by_cases hu : u ∈ halfOpenRectangle (0 : Fin k → ℝ) (fun _ => L)
  · by_cases hi : Function.Injective u
    · exact (indicator_of_mem (show u ∈ gaussianOffDiagonalWindow L k from ⟨hu, hi⟩) _).trans
        (indicator_of_mem hu _).symm
    · rw [indicator_of_notMem (show u ∉ gaussianOffDiagonalWindow L k from fun h => hi h.2),
        indicator_of_mem hu, gaussianSignChangeIntensity_eq_zero_of_not_injective _ hi]
  · rw [indicator_of_notMem (show u ∉ gaussianOffDiagonalWindow L k from fun h => hu h.1),
      indicator_of_notMem hu]

private theorem halfOpenWindow_ae_eq_closedWindow (L : ℝ) (k : ℕ) :
    halfOpenRectangle (0 : Fin k → ℝ) (fun _ => L) =ᵐ[volume] Icc (0 : Fin k → ℝ) (fun _ => L) := by
  rw [halfOpenRectangle, volume_pi]
  exact Measure.univ_pi_Ico_ae_eq_Icc

theorem integrableOn_gaussianSignChangeIntensity_closedWindow {L : ℝ} (hL : 0 < L) (k : ℕ) :
    IntegrableOn gaussianSignChangeIntensity (Icc (0 : Fin k → ℝ) (fun _ => L)) volume := by
  have h := (integrable_indicator_iff (measurableSet_gaussianOffDiagonalWindow L k)).mpr
    (integrableOn_gaussianSignChangeIntensity_offDiagonalWindow hL k)
  rw [intensity_indicator_offDiagonal_eq] at h
  exact (integrableOn_congr_set_ae (halfOpenWindow_ae_eq_closedWindow L k)).mp
    ((integrable_indicator_iff (measurableSet_halfOpenRectangle _ _)).mp h)

theorem setIntegral_gaussianSignChangeIntensity_offDiagonal_eq_closedWindow (L : ℝ) (k : ℕ) :
    (∫ u in gaussianOffDiagonalWindow L k, gaussianSignChangeIntensity u) =
      ∫ u in Icc (0 : Fin k → ℝ) (fun _ => L), gaussianSignChangeIntensity u := by
  rw [← setIntegral_congr_set (halfOpenWindow_ae_eq_closedWindow L k),
    ← integral_indicator (measurableSet_gaussianOffDiagonalWindow L k),
    intensity_indicator_offDiagonal_eq,
    integral_indicator (measurableSet_halfOpenRectangle _ _)]

theorem gaussian_factorialMoment_eq_intensity_closedWindow {L : ℝ} (hL : 0 < L) (k : ℕ) :
    (∫ ω, ((gaussianIntervalZeroCount 0 L ω).descFactorial k : ℝ) ∂gaussianCoefficientMeasure) =
      ∫ u in Icc (0 : Fin k → ℝ) (fun _ => L), gaussianSignChangeIntensity u :=
  (gaussian_factorialMoment_eq_intensity hL k).trans
    (setIntegral_gaussianSignChangeIntensity_offDiagonal_eq_closedWindow L k)

theorem gaussianZeroCount_mgf_hasSum_intensity_closedWindow {L : ℝ} (hL : 0 < L) (θ : ℝ) :
    HasSum (fun k : ℕ => (Real.exp θ-1)^k *
      ((∫ u in Icc (0 : Fin k → ℝ) (fun _ => L), gaussianSignChangeIntensity u) / (k.factorial : ℝ)))
      (mgf (gaussianZeroCount L) gaussianCoefficientMeasure θ) := by
  simpa only [setIntegral_gaussianSignChangeIntensity_offDiagonal_eq_closedWindow] using
    gaussianZeroCount_mgf_hasSum_intensity hL θ

theorem gaussianPowerSeriesZeroCount_mgf_hasSum_intensity {L : ℝ} (hL : 0 < L) (θ : ℝ) :
    HasSum (fun k : ℕ => (Real.exp θ-1)^k *
      ((∫ u in Icc (0 : Fin k → ℝ) (fun _ => L), gaussianSignChangeIntensity u) / (k.factorial : ℝ)))
      (mgf (fun ω => ({x | x ∈ Icc 0 (Real.tanh L) ∧ gaussianPowerSeries ω x = 0}.ncard : ℝ))
        gaussianCoefficientMeasure θ) := by
  have he : gaussianZeroCount L =ᵐ[gaussianCoefficientMeasure] (fun ω =>
      ({x | x ∈ Icc 0 (Real.tanh L) ∧ gaussianPowerSeries ω x = 0}.ncard : ℝ)) := by
    filter_upwards [gaussianIntervalZeroCount_ae_powerSeries] with ω hω
    simp only [gaussianZeroCount, hω 0 L, Real.tanh_zero]
  simpa only [mgf_congr he] using gaussianZeroCount_mgf_hasSum_intensity_closedWindow hL θ

end KacLimitSet2611
