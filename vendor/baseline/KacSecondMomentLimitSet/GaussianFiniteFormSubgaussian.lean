import KacLimitSet2611.GaussianFiniteForm
import Mathlib.Probability.Moments.SubGaussian

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators NNReal

namespace KacSecondMomentLimitSet

theorem gaussian_finite_form_has_subgaussian_mgf {N : ℕ} (a : Fin N → ℝ) {c : ℝ≥0}
    (ha : (∑ j, (a j)^2) ≤ c) :
    HasSubgaussianMGF (gaussianFiniteForm a) c gaussianCoefficientMeasure := by
  have hLaw := gaussianFiniteForm_map_eq_gaussianReal a
  refine ⟨?_,?_⟩
  · intro t
    change Integrable ((fun x : ℝ => Real.exp (t*x)) ∘ gaussianFiniteForm a) _
    rw [←integrable_map_measure
      (show AEStronglyMeasurable (fun x : ℝ => Real.exp (t*x)) (gaussianCoefficientMeasure.map (gaussianFiniteForm a)) from
        (by fun_prop : Continuous (fun x : ℝ => Real.exp (t*x))).aestronglyMeasurable)
      (measurable_gaussianFiniteForm a).aemeasurable,hLaw]
    exact integrable_exp_mul_gaussianReal t
  · intro t
    rw [mgf_gaussianReal hLaw t,zero_mul,zero_add]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha (sq_nonneg t)) (by norm_num))

theorem subgaussian_abs_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |X ω|} ≤ 2*Real.exp (-t^2/(2*c)) := by
  have hUpper := hX.measure_ge_le ht
  have hLower := hX.neg.measure_ge_le ht
  simp only [Pi.neg_apply] at hLower
  have hSub : {ω | t ≤ |X ω|} ⊆ {ω | t ≤ X ω} ∪ {ω | t ≤ -X ω} := by
    intro ω hω
    change t ≤ |X ω| at hω
    by_cases hx : 0 ≤ X ω
    · exact Or.inl (by simpa only [Set.mem_setOf_eq,abs_of_nonneg hx] using hω)
    · exact Or.inr (by simpa only [Set.mem_setOf_eq,abs_of_neg (lt_of_not_ge hx)] using hω)
  exact (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans (by linarith only [hUpper,hLower]))

end KacSecondMomentLimitSet
