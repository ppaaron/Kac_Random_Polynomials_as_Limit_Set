import KacFiniteMomentLimitSet.TruncationVariance

set_option autoImplicit false

/-! Standardization of the changing conditional truncations, with a
uniform moment bound and a cutoff bound suitable for block couplings. -/

open MeasureTheory ProbabilityTheory Set

namespace KacFiniteMomentLimitSet

noncomputable def truncationStandardize (ν : Measure ℝ) (B x : ℝ) : ℝ :=
  (x - truncationMean ν B) / Real.sqrt (truncationVariance ν B)

theorem truncationStandardize_measurable (ν : Measure ℝ) (B : ℝ) :
    Measurable (truncationStandardize ν B) := (measurable_id.sub_const _).div_const _

noncomputable def standardizedTruncationLaw (ν : Measure ℝ) (B : ℝ) : Measure ℝ :=
  (smallCoefficientLaw ν B).map (truncationStandardize ν B)

theorem standardizedTruncationLaw_probability {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {B : ℝ} (hMass : 1 / 2 ≤ ν.real (truncationSet B)) :
    IsProbabilityMeasure (standardizedTruncationLaw ν B) := by
  letI := smallCoefficientLaw_probability (truncation_mass_ne_zero hMass)
  exact Measure.isProbabilityMeasure_map (truncationStandardize_measurable ν B).aemeasurable

theorem truncationMean_abs_le_cutoff
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p B : ℝ}
    (hp : 1 ≤ p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMass : 1 / 2 ≤ ν.real (truncationSet B)) : |truncationMean ν B| ≤ B := by
  letI := smallCoefficientLaw_probability (truncation_mass_ne_zero hMass)
  have hId := conditional_id_integrable hp hM hMass
  have hNorm := norm_integral_le_integral_norm (μ := smallCoefficientLaw ν B) (fun x : ℝ => x)
  simp only [Real.norm_eq_abs] at hNorm
  have hBound : (∫ x : ℝ, |x| ∂smallCoefficientLaw ν B) ≤ B := by
    have h := integral_mono_ae hId.norm (integrable_const B) (smallCoefficientLaw_ae_bounded ν B)
    simpa only [Real.norm_eq_abs, integral_const, probReal_univ, smul_eq_mul, one_mul] using h
  exact hNorm.trans hBound

theorem standardized_truncation_unit_moments
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p B : ℝ}
    (hp : 2 ≤ p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMass : 1 / 2 ≤ ν.real (truncationSet B)) (hV : 0 < truncationVariance ν B) :
    (∫ x : ℝ, x ∂standardizedTruncationLaw ν B) = 0 ∧
      (∫ x : ℝ, x ^ 2 ∂standardizedTruncationLaw ν B) = 1 := by
  letI := smallCoefficientLaw_probability (truncation_mass_ne_zero hMass)
  have hId := conditional_id_integrable (by linarith : 1 ≤ p) hM hMass
  have hCenter : (∫ x : ℝ, x - truncationMean ν B ∂smallCoefficientLaw ν B) = 0 := by
    calc
      _ = (∫ x : ℝ, x ∂smallCoefficientLaw ν B) - ∫ _ : ℝ, truncationMean ν B ∂smallCoefficientLaw ν B :=
        integral_sub hId (integrable_const _)
      _ = 0 := by rw [integral_const]; simp [truncationMean]
  constructor
  · rw [standardizedTruncationLaw, integral_map (f := fun x : ℝ => x) (truncationStandardize_measurable ν B).aemeasurable
      measurable_id.aestronglyMeasurable]
    change (∫ x : ℝ, (x - truncationMean ν B) / Real.sqrt (truncationVariance ν B) ∂smallCoefficientLaw ν B) = 0
    rw [integral_div, hCenter, zero_div]
  · rw [standardizedTruncationLaw, integral_map (truncationStandardize_measurable ν B).aemeasurable
      (show AEStronglyMeasurable (fun x : ℝ => x ^ 2) _ by fun_prop)]
    change (∫ x : ℝ, ((x - truncationMean ν B) / Real.sqrt (truncationVariance ν B)) ^ 2 ∂smallCoefficientLaw ν B) = 1
    simp_rw [div_pow]
    rw [integral_div, Real.sq_sqrt hV.le]
    change truncationVariance ν B / truncationVariance ν B = 1
    exact div_self hV.ne'

theorem truncation_sqrt_variance_lower {ν : Measure ℝ} {B : ℝ}
    (hV : 1 / 2 ≤ truncationVariance ν B) : 1 / 2 ≤ Real.sqrt (truncationVariance ν B) := by
  apply (Real.le_sqrt (by norm_num) (by linarith)).mpr
  linarith

theorem standardized_truncation_ae_bounded
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p B : ℝ}
    (hB : 0 ≤ B) (hp : 1 ≤ p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMass : 1 / 2 ≤ ν.real (truncationSet B)) (hV : 1 / 2 ≤ truncationVariance ν B) :
    ∀ᵐ x ∂standardizedTruncationLaw ν B, |x| ≤ 4 * B := by
  have hs := truncation_sqrt_variance_lower hV
  have hs₀ : 0 < Real.sqrt (truncationVariance ν B) := by linarith
  have hMean := truncationMean_abs_le_cutoff hp hM hMass
  rw [standardizedTruncationLaw]
  apply (ae_map_iff (p := fun x : ℝ => |x| ≤ 4 * B) (truncationStandardize_measurable ν B).aemeasurable
    (measurableSet_le measurable_id.abs measurable_const)).mpr
  filter_upwards [smallCoefficientLaw_ae_bounded ν B] with x hx
  rw [truncationStandardize, abs_div, abs_of_pos hs₀]
  calc
    _ ≤ (2 * B) / Real.sqrt (truncationVariance ν B) :=
      div_le_div_of_nonneg_right (by linarith [abs_sub x (truncationMean ν B)]) hs₀.le
    _ ≤ (2 * B) / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hs
    _ = 4 * B := by ring

theorem standardized_truncation_power_moment_bound
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p B : ℝ}
    (hB : 1 ≤ B) (hp : 2 ≤ p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0)
    (hMass : 1 / 2 ≤ ν.real (truncationSet B)) (hV : 1 / 2 ≤ truncationVariance ν B) :
    Integrable (fun x : ℝ => |x| ^ p) (standardizedTruncationLaw ν B) ∧
      (∫ x : ℝ, |x| ^ p ∂standardizedTruncationLaw ν B) ≤
        ((2 : ℝ) ^ p * (2 * (∫ x : ℝ, |x| ^ p ∂ν) + (2 * (∫ x : ℝ, |x| ^ p ∂ν)) ^ p)) / (1 / 2 : ℝ) ^ p := by
  have hp₀ : 0 ≤ p := by linarith
  have hs := truncation_sqrt_variance_lower hV
  have hs₀ : 0 < Real.sqrt (truncationVariance ν B) := by linarith
  have hCtr := conditional_centered_power_moment_bound hB (by linarith : 1 ≤ p) hM hMean hMass
  have hPow (x : ℝ) : |truncationStandardize ν B x| ^ p =
      |x - truncationMean ν B| ^ p / (Real.sqrt (truncationVariance ν B)) ^ p := by
    rw [truncationStandardize, abs_div, abs_of_pos hs₀, Real.div_rpow (abs_nonneg _) hs₀.le]
  have hMeas : Measurable (fun x : ℝ => |x| ^ p) := measurable_id.abs.pow_const p
  have hInt : Integrable (fun x : ℝ => |x| ^ p) (standardizedTruncationLaw ν B) := by
    rw [standardizedTruncationLaw, integrable_map_measure hMeas.aestronglyMeasurable
      (truncationStandardize_measurable ν B).aemeasurable]
    change Integrable (fun x : ℝ => |truncationStandardize ν B x| ^ p) (smallCoefficientLaw ν B)
    simp_rw [hPow]
    exact hCtr.1.div_const _
  refine ⟨hInt, ?_⟩
  rw [standardizedTruncationLaw, integral_map (truncationStandardize_measurable ν B).aemeasurable hMeas.aestronglyMeasurable]
  simp_rw [hPow]
  rw [integral_div]
  calc
    _ ≤ ((2 : ℝ) ^ p * (2 * (∫ x : ℝ, |x| ^ p ∂ν) + (2 * (∫ x : ℝ, |x| ^ p ∂ν)) ^ p)) /
        (Real.sqrt (truncationVariance ν B)) ^ p := div_le_div_of_nonneg_right hCtr.2 (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow (by norm_num) hs hp₀)

end KacFiniteMomentLimitSet
