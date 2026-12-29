import KacSecondMomentLimitSet.AmplitudeCostBound
import KacSecondMomentLimitSet.SecondMomentBasics
import KacFiniteMomentLimitSet.ExponentialBudget

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem amplitude_exponential_integrable
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {L : ℝ}
    (hL : 0 < L) (hM : FiniteSecondMoment ν) (i : ℕ) :
    Integrable (fun x => Real.exp (amplitudeCost L i x)) ν := by
  simpa only [one_mul] using
    (KacFiniteMomentLimitSet.outlierCost_mgf_le (a := 1) (p := 2) (θ := 1)
      (amplitudeThreshold_pos hL i) (by norm_num) (by norm_num) (by norm_num)
      (finite_second_moment_abs_rpow_two hM)).1

theorem sum_amplitude_mgf_excess_le
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {L : ℝ}
    (hL : 0 < L) (hM : FiniteSecondMoment ν) (n : ℕ) :
    (∑ i ∈ range n, ((∫ x : ℝ, Real.exp (amplitudeCost L i x) ∂ν) - 1)) ≤
      (2 * Real.exp 1 / L ^ 2) * (∫ x : ℝ, x ^ 2 ∂ν) := by
  have hI (i : ℕ) := amplitude_exponential_integrable hL hM i
  have hSubI (i : ℕ) := (hI i).sub (integrable_const (1 : ℝ))
  calc
    _ = ∑ i ∈ range n, ∫ x : ℝ, (Real.exp (amplitudeCost L i x) - 1) ∂ν := by
      apply Finset.sum_congr rfl
      intro i _hi
      rw [integral_sub (hI i) (integrable_const (1 : ℝ))]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ = ∫ x : ℝ, ∑ i ∈ range n, (Real.exp (amplitudeCost L i x) - 1) ∂ν :=
      (integral_finset_sum _ (fun i _ => hSubI i)).symm
    _ ≤ ∫ x : ℝ, (2 * Real.exp 1 / L ^ 2) * x ^ 2 ∂ν :=
      integral_mono (integrable_finset_sum _ (fun i _ => hSubI i)) (hM.const_mul _)
        (sum_amplitude_exponential_excess_le hL n)
    _ = _ := integral_const_mul _ _

/-- The lambda-one case of the paper's uniform finite-variance amplitude budget. -/
theorem finite_second_moment_amplitude_budget
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {L : ℝ}
    (hL : 0 < L) (hM : FiniteSecondMoment ν) (n : ℕ) :
    Integrable (fun ξ => Real.exp (∑ i ∈ range n, amplitudeCost L i (ξ i)))
        (KacLimitSet2611.iidCoefficientMeasure ν) ∧
      (∫ ξ, Real.exp (∑ i ∈ range n, amplitudeCost L i (ξ i))
        ∂KacLimitSet2611.iidCoefficientMeasure ν) ≤
        Real.exp ((2 * Real.exp 1 / L ^ 2) * (∫ x : ℝ, x ^ 2 ∂ν)) := by
  let P := KacLimitSet2611.iidCoefficientMeasure ν
  let a (i : ℕ) := (∫ x : ℝ, Real.exp (amplitudeCost L i x) ∂ν) - 1
  let W (i : ℕ) (ξ : ℕ → ℝ) := amplitudeCost L i (ξ i)
  have hmeas (i : ℕ) : Measurable (amplitudeCost L i) := measurable_amplitudeCost L i
  have hWind : iIndepFun W P :=
    (KacLimitSet2611.iidCoefficient_independent ν).comp (amplitudeCost L) hmeas
  have hWmeas (i : ℕ) : Measurable (W i) := (hmeas i).comp (measurable_pi_apply i)
  have hOne (i : ℕ) : Integrable (fun ξ => Real.exp (1 * W i ξ)) P ∧
      mgf (W i) P 1 ≤ 1 + a i := by
    have hν := amplitude_exponential_integrable hL hM i
    have hLaw := KacLimitSet2611.iidCoefficient_hasLaw ν i
    have hEval : MeasurePreserving (fun ξ : ℕ → ℝ => ξ i) P ν :=
      ⟨measurable_pi_apply i, hLaw.map_eq⟩
    have hMapI : Integrable (fun x => Real.exp (amplitudeCost L i x))
        (P.map (fun ξ : ℕ → ℝ => ξ i)) := by
      rw [hEval.map_eq]
      exact hν
    refine ⟨by simpa only [one_mul] using hMapI.comp_measurable hEval.measurable, ?_⟩
    change (∫ ξ, Real.exp (1 * amplitudeCost L i (ξ i)) ∂P) ≤ _
    simp only [one_mul]
    have hEq : (∫ ξ, Real.exp (amplitudeCost L i (ξ i)) ∂P) =
        ∫ x : ℝ, Real.exp (amplitudeCost L i x) ∂ν := by
      simpa only [Function.comp_apply] using
        hLaw.integral_comp (hmeas i).exp.aestronglyMeasurable
    rw [hEq]
    dsimp only [a]
    linarith
  have h := KacFiniteMomentLimitSet.independent_exponential_budget hWind hWmeas
    (range n) 1 a (fun i _ => (hOne i).1) (fun i _ => (hOne i).2)
  refine ⟨by simpa only [one_mul] using h.1, ?_⟩
  apply (show (∫ ξ, Real.exp (∑ i ∈ range n, amplitudeCost L i (ξ i)) ∂P) ≤
      Real.exp (∑ i ∈ range n, a i) by simpa only [one_mul] using h.2).trans
  exact Real.exp_le_exp.mpr (sum_amplitude_mgf_excess_le hL hM n)

end KacSecondMomentLimitSet
