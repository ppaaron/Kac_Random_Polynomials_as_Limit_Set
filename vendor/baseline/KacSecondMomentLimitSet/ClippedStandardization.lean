import KacSecondMomentLimitSet.SecondMomentTruncationLimits

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

noncomputable def clippedCoefficient (B : ℝ) : ℝ → ℝ :=
  (truncationSet B).indicator id

noncomputable def clippedMean (ν : Measure ℝ) (B : ℝ) : ℝ := ∫ x, clippedCoefficient B x ∂ν

noncomputable def clippedVariance (ν : Measure ℝ) (B : ℝ) : ℝ :=
  ∫ x, (clippedCoefficient B x - clippedMean ν B) ^ 2 ∂ν

noncomputable def clippedStandardize (ν : Measure ℝ) (B x : ℝ) : ℝ :=
  (clippedCoefficient B x - clippedMean ν B) / Real.sqrt (clippedVariance ν B)

noncomputable def clippedStandardLaw (ν : Measure ℝ) (B : ℝ) : Measure ℝ :=
  ν.map (clippedStandardize ν B)

theorem measurable_clippedCoefficient (B : ℝ) : Measurable (clippedCoefficient B) :=
  measurable_id.indicator (truncationSet_measurable B)

theorem measurable_clippedStandardize (ν : Measure ℝ) (B : ℝ) :
    Measurable (clippedStandardize ν B) :=
  ((measurable_clippedCoefficient B).sub_const _).div_const _

theorem clippedCoefficient_abs_le {B : ℝ} (hB : 0 ≤ B) (x : ℝ) : |clippedCoefficient B x| ≤ B := by
  by_cases hx : x ∈ truncationSet B
  · simpa only [clippedCoefficient, Set.indicator_of_mem hx, id_eq] using hx
  · simpa only [clippedCoefficient, Set.indicator_of_notMem hx, abs_zero] using hB

theorem clippedCoefficient_memLp {ν : Measure ℝ} [IsProbabilityMeasure ν] {B : ℝ}
    (hB : 0 ≤ B) : MemLp (clippedCoefficient B) 2 ν := by
  exact MemLp.of_bound (measurable_clippedCoefficient B).aestronglyMeasurable B
    (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using clippedCoefficient_abs_le hB x))

theorem clippedMean_eq_setIntegral (ν : Measure ℝ) (B : ℝ) :
    clippedMean ν B = ∫ x : ℝ in truncationSet B, x ∂ν := by
  rw [clippedMean, clippedCoefficient, integral_indicator (truncationSet_measurable B)]
  rfl

theorem clipped_square_integral_eq_setIntegral (ν : Measure ℝ) (B : ℝ) :
    (∫ x, (clippedCoefficient B x) ^ 2 ∂ν) = ∫ x : ℝ in truncationSet B, x ^ 2 ∂ν := by
  have heq : (fun x => (clippedCoefficient B x) ^ 2) = (truncationSet B).indicator (fun x : ℝ => x ^ 2) := by
    funext x
    by_cases hx : x ∈ truncationSet B <;> simp [clippedCoefficient, hx]
  rw [heq, integral_indicator (truncationSet_measurable B)]

theorem clippedVariance_eq_second_sub_mean_sq
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {B : ℝ} (hB : 0 ≤ B) :
    clippedVariance ν B = (∫ x, (clippedCoefficient B x) ^ 2 ∂ν) - (clippedMean ν B) ^ 2 := by
  have hL := clippedCoefficient_memLp (ν := ν) hB
  have hI := hL.integrable (by norm_num)
  unfold clippedVariance
  simp_rw [show ∀ x : ℝ, (clippedCoefficient B x - clippedMean ν B) ^ 2 =
    (clippedCoefficient B x) ^ 2 - (2 * clippedMean ν B) * clippedCoefficient B x + (clippedMean ν B) ^ 2 by intro x; ring]
  have hAdd := integral_add (hL.integrable_sq.sub (hI.const_mul (2 * clippedMean ν B)))
    (integrable_const (clippedMean ν B ^ 2))
  simp only [Pi.sub_apply] at hAdd
  rw [hAdd,
    integral_sub hL.integrable_sq (hI.const_mul _), integral_const_mul, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  change _ - (2 * clippedMean ν B) * clippedMean ν B + clippedMean ν B ^ 2 = _
  ring

theorem clippedStandardLaw_probability {ν : Measure ℝ} [IsProbabilityMeasure ν] (B : ℝ) :
    IsProbabilityMeasure (clippedStandardLaw ν B) :=
  Measure.isProbabilityMeasure_map (measurable_clippedStandardize ν B).aemeasurable

theorem clipped_standard_unit_moments
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {B : ℝ} (hB : 0 ≤ B)
    (hV : 0 < clippedVariance ν B) :
    (∫ x : ℝ, x ∂clippedStandardLaw ν B) = 0 ∧
      (∫ x : ℝ, x ^ 2 ∂clippedStandardLaw ν B) = 1 := by
  have hI := (clippedCoefficient_memLp (ν := ν) hB).integrable (by norm_num)
  constructor
  · rw [clippedStandardLaw, integral_map (f := fun x : ℝ => x)
      (measurable_clippedStandardize ν B).aemeasurable measurable_id.aestronglyMeasurable]
    change (∫ x, (clippedCoefficient B x - clippedMean ν B) / Real.sqrt (clippedVariance ν B) ∂ν) = 0
    rw [integral_div, integral_sub hI (integrable_const _), integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul, clippedMean, sub_self, zero_div]
  · rw [clippedStandardLaw, integral_map (measurable_clippedStandardize ν B).aemeasurable
      (show AEStronglyMeasurable (fun x : ℝ => x ^ 2) _ by fun_prop)]
    change (∫ x, ((clippedCoefficient B x - clippedMean ν B) / Real.sqrt (clippedVariance ν B)) ^ 2 ∂ν) = 1
    simp_rw [div_pow]
    rw [integral_div, Real.sq_sqrt hV.le]
    exact div_self hV.ne'

theorem clippedStandardize_abs_bound
    {ν : Measure ℝ} {B : ℝ} (hB : 0 ≤ B) (hV : 0 < clippedVariance ν B) (x : ℝ) :
    |clippedStandardize ν B x| ≤ (B + |clippedMean ν B|) / Real.sqrt (clippedVariance ν B) := by
  rw [clippedStandardize, abs_div, abs_of_pos (Real.sqrt_pos.mpr hV)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hh := abs_sub (clippedCoefficient B x) (clippedMean ν B)
  have hc := clippedCoefficient_abs_le hB x
  linarith only [hh, hc]

theorem clipped_standard_finite_third_moment
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {B : ℝ} (hB : 0 ≤ B)
    (hV : 0 < clippedVariance ν B) :
    Integrable (fun x : ℝ => |x| ^ (3 : ℝ)) (clippedStandardLaw ν B) := by
  letI := clippedStandardLaw_probability (ν := ν) B
  let R := (B + |clippedMean ν B|) / Real.sqrt (clippedVariance ν B)
  have hBound : ∀ᵐ x ∂clippedStandardLaw ν B, |x| ≤ R := by
    apply (ae_map_iff (measurable_clippedStandardize ν B).aemeasurable
      (measurableSet_le measurable_id.abs measurable_const)).mpr
    exact ae_of_all _ (clippedStandardize_abs_bound hB hV)
  have heq : (fun x : ℝ => |x| ^ (3 : ℝ)) = (fun x : ℝ => |x| ^ (3 : ℕ)) := by
    funext x
    exact Real.rpow_natCast |x| 3
  rw [heq]
  apply (integrable_const (R ^ 3)).mono' ((measurable_id.abs.pow_const (3 : ℕ)).aestronglyMeasurable)
  filter_upwards [hBound] with x hx
  simpa only [Real.rpow_natCast, Real.norm_eq_abs, abs_pow, abs_abs] using
    pow_le_pow_left₀ (abs_nonneg x) hx 3

theorem second_moment_clipped_mean_tendsto_zero
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) : Tendsto (clippedMean ν) atTop (𝓝 0) := by
  have hh := truncation_setIntegral_tendsto (finite_second_moment_integrable hM)
  change Tendsto (fun B => clippedMean ν B) atTop (𝓝 0)
  simp_rw [clippedMean_eq_setIntegral]
  simpa only [clippedMean_eq_setIntegral, hMean] using hh

theorem second_moment_clipped_variance_tendsto_one
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1) :
    Tendsto (clippedVariance ν) atTop (𝓝 1) := by
  have hm := second_moment_clipped_mean_tendsto_zero hM hMean
  have hs : Tendsto (fun B => ∫ x, (clippedCoefficient B x) ^ 2 ∂ν) atTop (𝓝 1) := by
    simpa only [clipped_square_integral_eq_setIntegral, hSecond] using truncation_setIntegral_tendsto hM
  have heq : (fun B => (∫ x, (clippedCoefficient B x) ^ 2 ∂ν) - clippedMean ν B ^ 2) =ᶠ[atTop]
      clippedVariance ν := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with B hB
    exact (clippedVariance_eq_second_sub_mean_sq hB).symm
  exact (tendsto_congr' heq).mp (by simpa only [zero_pow (by norm_num : 2 ≠ 0), sub_zero] using hs.sub (hm.pow 2))

end KacSecondMomentLimitSet
