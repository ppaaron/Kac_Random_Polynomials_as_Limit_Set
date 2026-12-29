import KacSecondMomentLimitSet.SecondMomentBasics
import KacFiniteMomentLimitSet.StandardizedTruncation

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

theorem truncation_setIntegral_tendsto
    {ν : Measure ℝ} {f : ℝ → ℝ} (hf : Integrable f ν) :
    Tendsto (fun B : ℝ => ∫ x in truncationSet B, f x ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := ν)
    (F := fun B : ℝ => (truncationSet B).indicator f) (f := f) (fun x => ‖f x‖)
    (Eventually.of_forall (fun B => (hf.indicator (truncationSet_measurable B)).aestronglyMeasurable))
    (Eventually.of_forall (fun B => ae_of_all _ (fun x => by
      by_cases hx : x ∈ truncationSet B <;> simp [hx]))) hf.norm (ae_of_all _ (fun x => by
        have hEq : (fun B : ℝ => (truncationSet B).indicator f x) =ᶠ[atTop] (fun _ => f x) := by
          filter_upwards [eventually_ge_atTop |x|] with B hB
          exact Set.indicator_of_mem (show x ∈ truncationSet B from hB) f
        exact (tendsto_congr' hEq).mpr tendsto_const_nhds))
  simpa only [integral_indicator (truncationSet_measurable _)] using h

theorem truncation_mass_tendsto_one
    {ν : Measure ℝ} [IsProbabilityMeasure ν] :
    Tendsto (fun B : ℝ => ν.real (truncationSet B)) atTop (𝓝 1) := by
  simpa using (truncation_setIntegral_tendsto (ν := ν) (integrable_const (1 : ℝ)))

theorem second_moment_truncation_mean_tendsto_zero
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) :
    Tendsto (truncationMean ν) atTop (𝓝 0) := by
  have hm := truncation_setIntegral_tendsto (finite_second_moment_integrable hM)
  have hq := (truncation_mass_tendsto_one (ν := ν)).inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  change Tendsto (fun B => ∫ x : ℝ, x ∂smallCoefficientLaw ν B) atTop (𝓝 0)
  simp_rw [smallCoefficientLaw_integral]
  simpa only [hMean, inv_one, mul_zero] using hq.mul hm

theorem second_moment_truncation_second_tendsto_one
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1) :
    Tendsto (fun B : ℝ => ∫ x : ℝ, x ^ 2 ∂smallCoefficientLaw ν B) atTop (𝓝 1) := by
  have hm := truncation_setIntegral_tendsto hM
  have hq := (truncation_mass_tendsto_one (ν := ν)).inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  simpa only [smallCoefficientLaw_integral, hSecond, inv_one, one_mul] using hq.mul hm

theorem second_moment_truncation_variance_tendsto_one
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1) :
    Tendsto (truncationVariance ν) atTop (𝓝 1) := by
  have ht := (second_moment_truncation_second_tendsto_one hM hSecond).sub
    ((second_moment_truncation_mean_tendsto_zero hM hMean).pow 2)
  have hEq : (fun B => (∫ x : ℝ, x ^ 2 ∂smallCoefficientLaw ν B) - (truncationMean ν B) ^ 2) =ᶠ[atTop]
      truncationVariance ν := by
    filter_upwards [eventually_truncation_mass_lower (by norm_num : (0 : ℝ) < 2)
      (finite_second_moment_abs_rpow_two hM)] with B hB
    exact (truncationVariance_eq_second_sub_mean_sq (by norm_num : (2 : ℝ) ≤ 2)
      (finite_second_moment_abs_rpow_two hM) hB.2).symm
  exact (tendsto_congr' hEq).mp (by simpa only [zero_pow (by norm_num : 2 ≠ 0), sub_zero] using ht)

theorem second_moment_eventually_truncation_unit_bounds
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1) :
    ∀ᶠ B : ℝ in atTop, 1 ≤ B ∧ 1 / 2 ≤ ν.real (truncationSet B) ∧
      1 / 2 ≤ truncationVariance ν B ∧ truncationVariance ν B ≤ 3 / 2 := by
  filter_upwards [eventually_truncation_mass_lower (by norm_num : (0 : ℝ) < 2)
    (finite_second_moment_abs_rpow_two hM),
    (second_moment_truncation_variance_tendsto_one hM hMean hSecond).eventually
      (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3 / 2))]
    with B hRegular hVar
  exact ⟨hRegular.1, hRegular.2, hVar.1, hVar.2⟩

theorem second_moment_square_tail_tendsto_zero
    {ν : Measure ℝ} (hM : FiniteSecondMoment ν) :
    Tendsto (fun B : ℝ => ∫ x : ℝ in {x | B < |x|}, x ^ 2 ∂ν) atTop (𝓝 0) := by
  have hEq (B : ℝ) : (∫ x : ℝ in {x | B < |x|}, x ^ 2 ∂ν) =
      (∫ x : ℝ, x ^ 2 ∂ν) - (∫ x : ℝ in truncationSet B, x ^ 2 ∂ν) := by
    have hc : (truncationSet B)ᶜ = {x : ℝ | B < |x|} := by ext x; simp [truncationSet]
    have hh := integral_add_compl (truncationSet_measurable B) hM
    rw [hc] at hh
    linarith only [hh]
  simp_rw [hEq]
  have hc : Tendsto (fun _ : ℝ => ∫ x : ℝ, x ^ 2 ∂ν) atTop (𝓝 (∫ x : ℝ, x ^ 2 ∂ν)) := tendsto_const_nhds
  simpa only [sub_self] using hc.sub (truncation_setIntegral_tendsto hM)

end KacSecondMomentLimitSet
