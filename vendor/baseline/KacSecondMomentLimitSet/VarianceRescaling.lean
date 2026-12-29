import KacSecondMomentLimitSet.SecondMomentBasics
import KacLimitSet2611.KacPositiveVarianceLowerLimits

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace KacSecondMomentLimitSet

theorem fullConclusion_scale_coefficients (ξ : ℕ → ℝ) {a : ℝ} (ha : a ≠ 0) :
    FullConclusion (fun j => a * ξ j) ↔ FullConclusion ξ := by
  simp only [FullConclusion, InnerConclusion, ExteriorConclusion, WholeLineConclusion,
    KacLimitSet2611.normalizedRootCount_scale_coefficients ξ ha]

theorem iid_result_of_standardized_result
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hMean : Centered ν) (hSecond : PositiveSecondMoment ν)
    (hUnit : ∀ (ν₁ : Measure ℝ) [IsProbabilityMeasure ν₁], Standardized ν₁ →
      ∀ᵐ ξ ∂KacLimitSet2611.iidCoefficientMeasure ν₁, FullConclusion ξ) :
    ∀ᵐ ξ ∂KacLimitSet2611.iidCoefficientMeasure ν, FullConclusion ξ := by
  let v := ∫ x : ℝ, x ^ 2 ∂ν
  let a := (Real.sqrt v)⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos_of_pos hSecond)
  let f (x : ℝ) := a * x
  have hf : Measurable f := measurable_const.mul measurable_id
  let ν₁ := ν.map f
  letI : IsProbabilityMeasure ν₁ := Measure.isProbabilityMeasure_map hf.aemeasurable
  have hm₁ : (∫ x : ℝ, x ∂ν₁) = 0 := by
    change (∫ x : ℝ, x ∂ν.map f) = 0
    rw [integral_map (f := fun x : ℝ => x) hf.aemeasurable measurable_id.aestronglyMeasurable]
    change (∫ x : ℝ, a * x ∂ν) = 0
    rw [integral_const_mul, hMean, mul_zero]
  have hv₁ : (∫ x : ℝ, x ^ 2 ∂ν₁) = 1 := by
    change (∫ x : ℝ, x ^ 2 ∂ν.map f) = 1
    rw [integral_map (f := fun x : ℝ => x ^ 2) hf.aemeasurable (by fun_prop)]
    change (∫ x : ℝ, (a * x) ^ 2 ∂ν) = 1
    simp_rw [mul_pow]
    rw [integral_const_mul, show a ^ 2 = v⁻¹ by
      dsimp only [a]; rw [inv_pow, Real.sq_sqrt hSecond.le]]
    exact inv_mul_cancel₀ hSecond.ne'
  let F (ξ : ℕ → ℝ) (j : ℕ) := f (ξ j)
  have hF : MeasurePreserving F (KacLimitSet2611.iidCoefficientMeasure ν)
      (KacLimitSet2611.iidCoefficientMeasure ν₁) := by
    apply KacLimitSet2611.measurePreserving_iidCoefficientPaths
    · exact fun j => hf.comp (measurable_pi_apply j)
    · exact (KacLimitSet2611.iidCoefficient_independent ν).comp (fun _ => f) (fun _ => hf)
    · intro j
      change (KacLimitSet2611.iidCoefficientMeasure ν).map
        (f ∘ fun ξ : ℕ → ℝ => ξ j) = ν₁
      rw [← Measure.map_map hf (measurable_pi_apply j), (KacLimitSet2611.iidCoefficient_hasLaw ν j).map_eq]
  filter_upwards [hF.quasiMeasurePreserving.ae (hUnit ν₁ ⟨hm₁, hv₁⟩)] with ξ h
  exact (fullConclusion_scale_coefficients ξ ha.ne').mp h

theorem paper_target_of_standardized_result
    (hUnit : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], Standardized ν →
      ∀ᵐ ξ ∂KacLimitSet2611.iidCoefficientMeasure ν, FullConclusion ξ) :
    PaperTheorem11 := by
  intro ν hProb hMean _hM hSecond
  letI : IsProbabilityMeasure ν := hProb
  exact iid_result_of_standardized_result hMean hSecond hUnit

end KacSecondMomentLimitSet
