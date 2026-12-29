import KacSecondMomentLimitSet.FiniteComplexFormSecondMoment
import KacSecondMomentLimitSet.SecondMomentBasics
import KacLimitSet2611.ExponentialCoefficientLaw

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem iid_finite_complex_form_second_moment {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hM : FiniteSecondMoment ν) (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x^2 ∂ν) = 1)
    (a : ℕ → ℂ) (S : Finset ℕ) :
    Integrable (fun ξ : ℕ → ℝ => ‖∑ i ∈ S, a i*(ξ i : ℂ)‖^2) (iidCoefficientMeasure ν) ∧
      (∫ ξ : ℕ → ℝ, ‖∑ i ∈ S, a i*(ξ i : ℂ)‖^2 ∂iidCoefficientMeasure ν) = ∑ i ∈ S, ‖a i‖^2 := by
  have hEval (i : ℕ) : MeasurePreserving (fun ξ : ℕ → ℝ => ξ i) (iidCoefficientMeasure ν) ν :=
    ⟨measurable_pi_apply i,(iidCoefficient_hasLaw ν i).map_eq⟩
  have hX (i : ℕ) : MemLp (fun ξ : ℕ → ℝ => ξ i) 2 (iidCoefficientMeasure ν) :=
    (finite_second_moment_memLp hM).comp_measurePreserving (hEval i)
  have hMeans (i : ℕ) : (∫ ξ : ℕ → ℝ, ξ i ∂iidCoefficientMeasure ν) = 0 :=
    ((iidCoefficient_hasLaw ν i).integral_comp measurable_id.aestronglyMeasurable).trans hMean
  have hSeconds (i : ℕ) : (∫ ξ : ℕ → ℝ, (ξ i)^2 ∂iidCoefficientMeasure ν) = 1 :=
    ((iidCoefficient_hasLaw ν i).integral_comp (measurable_id.pow_const (2 : ℕ)).aestronglyMeasurable).trans hSecond
  exact finite_centered_complex_form_second_moment hX hMeans hSeconds (iidCoefficient_independent ν) a S

end KacSecondMomentLimitSet
