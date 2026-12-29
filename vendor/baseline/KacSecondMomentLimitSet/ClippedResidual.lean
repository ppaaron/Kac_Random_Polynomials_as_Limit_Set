import KacSecondMomentLimitSet.ClippedStandardization
import KacFiniteMomentLimitSet.CouplingErrorQuadraticBound

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

noncomputable def clippedResidual (ν : Measure ℝ) (B x : ℝ) : ℝ := x - clippedStandardize ν B x

theorem measurable_clippedResidual (ν : Measure ℝ) (B : ℝ) : Measurable (clippedResidual ν B) :=
  measurable_id.sub (measurable_clippedStandardize ν B)

theorem clippedStandardize_memLp {ν : Measure ℝ} [IsProbabilityMeasure ν] {B : ℝ}
    (hB : 0 ≤ B) (hV : 0 < clippedVariance ν B) : MemLp (clippedStandardize ν B) 2 ν := by
  exact MemLp.of_bound (measurable_clippedStandardize ν B).aestronglyMeasurable
    ((B + |clippedMean ν B|) / Real.sqrt (clippedVariance ν B))
    (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using clippedStandardize_abs_bound hB hV x))

theorem clippedStandardize_unit_moments_original
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {B : ℝ}
    (hB : 0 ≤ B) (hV : 0 < clippedVariance ν B) :
    (∫ x, clippedStandardize ν B x ∂ν) = 0 ∧
      (∫ x, (clippedStandardize ν B x) ^ 2 ∂ν) = 1 := by
  have hLaw : HasLaw (clippedStandardize ν B) (clippedStandardLaw ν B) ν :=
    ⟨(measurable_clippedStandardize ν B).aemeasurable, rfl⟩
  have hUnit := clipped_standard_unit_moments hB hV
  constructor
  · have heq : (∫ x, clippedStandardize ν B x ∂ν) = ∫ x : ℝ, x ∂clippedStandardLaw ν B :=
      hLaw.integral_comp measurable_id.aestronglyMeasurable
    exact heq.trans hUnit.1
  · have heq : (∫ x, (clippedStandardize ν B x) ^ 2 ∂ν) = ∫ x : ℝ, x ^ 2 ∂clippedStandardLaw ν B :=
      hLaw.integral_comp (measurable_id.pow_const (2 : ℕ)).aestronglyMeasurable
    exact heq.trans hUnit.2

theorem clippedResidual_memLp
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν) {B : ℝ}
    (hB : 0 ≤ B) (hV : 0 < clippedVariance ν B) : MemLp (clippedResidual ν B) 2 ν :=
  (finite_second_moment_memLp hM).sub (clippedStandardize_memLp hB hV)

theorem clippedResidual_mean_zero
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) {B : ℝ} (hB : 0 ≤ B) (hV : 0 < clippedVariance ν B) :
    (∫ x, clippedResidual ν B x ∂ν) = 0 := by
  change (∫ x, x - clippedStandardize ν B x ∂ν) = 0
  rw [integral_sub (finite_second_moment_integrable hM)
    ((clippedStandardize_memLp hB hV).integrable (by norm_num)), hMean,
    (clippedStandardize_unit_moments_original hB hV).1, sub_self]

theorem clippedResidual_second_bound
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν) {B : ℝ}
    (hB : 0 ≤ B) (hV : 0 < clippedVariance ν B) :
    (∫ x, (clippedResidual ν B x) ^ 2 ∂ν) ≤
      4 * ((∫ x : ℝ in {x | B < |x|}, x ^ 2 ∂ν) + (clippedMean ν B) ^ 2 +
        (Real.sqrt (clippedVariance ν B) - 1) ^ 2) := by
  let E := {x : ℝ | B < |x|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const measurable_id.abs
  have hTailEq : (fun x => (x - clippedCoefficient B x) ^ 2) = E.indicator (fun x : ℝ => x ^ 2) := by
    funext x
    by_cases hx : |x| ≤ B
    · have hIn : x ∈ truncationSet B := hx
      have hNot : x ∉ E := not_lt.mpr hx
      simp only [clippedCoefficient, Set.indicator_of_mem hIn, id_eq, sub_self, zero_pow (by norm_num : 2 ≠ 0),
        Set.indicator_of_notMem hNot]
    · have hNot : x ∉ truncationSet B := hx
      have hIn : x ∈ E := lt_of_not_ge hx
      simp only [clippedCoefficient, Set.indicator_of_notMem hNot, sub_zero, Set.indicator_of_mem hIn]
  have hPoint (x : ℝ) : (clippedResidual ν B x) ^ 2 ≤
      4 * (E.indicator (fun x : ℝ => x ^ 2) x + clippedMean ν B ^ 2 +
        (Real.sqrt (clippedVariance ν B) - 1) ^ 2 * (clippedStandardize ν B x) ^ 2) := by
    have hs : Real.sqrt (clippedVariance ν B) * clippedStandardize ν B x = clippedCoefficient B x - clippedMean ν B := by
      dsimp only [clippedStandardize]
      exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr hV).ne'
    have hId : (x - clippedCoefficient B x) + clippedMean ν B +
        (Real.sqrt (clippedVariance ν B) - 1) * clippedStandardize ν B x = clippedResidual ν B x := by
      dsimp only [clippedResidual]
      nlinarith only [hs]
    have hh := four_term_square_le (x - clippedCoefficient B x) (clippedMean ν B)
      ((Real.sqrt (clippedVariance ν B) - 1) * clippedStandardize ν B x) 0
    rw [add_zero, hId] at hh
    have hTail : (x - clippedCoefficient B x) ^ 2 = E.indicator (fun x : ℝ => x ^ 2) x := congrFun hTailEq x
    simpa only [hTail, mul_pow, zero_pow (by norm_num : 2 ≠ 0), add_zero] using hh
  have hTailI := hM.indicator hE
  have hStdI := (clippedStandardize_memLp hB hV).integrable_sq
  have hAddI := hTailI.add (integrable_const (clippedMean ν B ^ 2))
  have hRightI := (hAddI.add (hStdI.const_mul ((Real.sqrt (clippedVariance ν B) - 1) ^ 2))).const_mul 4
  have hAdd := integral_add hAddI (hStdI.const_mul ((Real.sqrt (clippedVariance ν B) - 1) ^ 2))
  have hA := integral_add hTailI (integrable_const (clippedMean ν B ^ 2))
  simp only [Pi.add_apply] at hAdd hA
  calc
    _ ≤ ∫ x, 4 * (E.indicator (fun x : ℝ => x ^ 2) x + clippedMean ν B ^ 2 +
        (Real.sqrt (clippedVariance ν B) - 1) ^ 2 * (clippedStandardize ν B x) ^ 2) ∂ν :=
      integral_mono (clippedResidual_memLp hM hB hV).integrable_sq hRightI hPoint
    _ = _ := by
      rw [integral_const_mul, hAdd, hA, integral_const_mul,
        integral_indicator hE, integral_const, (clippedStandardize_unit_moments_original hB hV).2]
      simp only [probReal_univ, smul_eq_mul, one_mul, mul_one, E]

theorem second_moment_clippedResidual_second_tendsto_zero
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1) :
    Tendsto (fun B : ℝ => ∫ x, (clippedResidual ν B x) ^ 2 ∂ν) atTop (𝓝 0) := by
  have hVar := second_moment_clipped_variance_tendsto_one hM hMean hSecond
  have hSqrt : Tendsto (fun B => Real.sqrt (clippedVariance ν B)) atTop (𝓝 1) := by
    simpa only [Real.sqrt_one] using Real.continuous_sqrt.continuousAt.tendsto.comp hVar
  have hLimit := ((second_moment_square_tail_tendsto_zero hM).add
    ((second_moment_clipped_mean_tendsto_zero hM hMean).pow 2)).add ((hSqrt.sub_const 1).pow 2)
  have hLimit' : Tendsto (fun B => 4 * ((∫ x : ℝ in {x | B < |x|}, x ^ 2 ∂ν) + clippedMean ν B ^ 2 +
      (Real.sqrt (clippedVariance ν B) - 1) ^ 2)) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0), add_zero, sub_self, mul_zero] using hLimit.const_mul 4
  apply squeeze_zero' (Eventually.of_forall (fun B => integral_nonneg (fun x => sq_nonneg _))) _ hLimit'
  filter_upwards [eventually_ge_atTop (0 : ℝ), hVar.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with B hB hV
  exact clippedResidual_second_bound hM hB hV

end KacSecondMomentLimitSet
