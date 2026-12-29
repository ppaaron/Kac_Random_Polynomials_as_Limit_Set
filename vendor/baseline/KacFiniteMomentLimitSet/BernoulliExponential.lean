import KacFiniteMomentLimitSet.ExponentialBudget

set_option autoImplicit false

/-! Exact Bernoulli exponential moments and their finite independent sum
bound. The mean parameter is the sum of the actual event probabilities. -/

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem indicator_one_exponential_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Set Ω} (hE : MeasurableSet E) (θ : ℝ) :
    Integrable (fun ω => Real.exp (θ * E.indicator (fun _ => (1 : ℝ)) ω)) P ∧
      mgf (E.indicator (fun _ => (1 : ℝ))) P θ = 1 + (Real.exp θ - 1) * P.real E := by
  classical
  have hI : Integrable (E.indicator (fun _ => (1 : ℝ))) P := (integrable_const 1).indicator hE
  have hEq : (fun ω => Real.exp (θ * E.indicator (fun _ => (1 : ℝ)) ω)) =
      fun ω => 1 + (Real.exp θ - 1) * E.indicator (fun _ => (1 : ℝ)) ω := by
    funext ω
    by_cases hω : ω ∈ E <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hω]
  rw [hEq]
  refine ⟨(integrable_const 1).add (hI.const_mul _), ?_⟩
  change (∫ ω, Real.exp (θ * E.indicator (fun _ => (1 : ℝ)) ω) ∂P) = _
  rw [hEq, integral_add (integrable_const 1) (hI.const_mul _), integral_const_mul,
    integral_indicator_const 1 hE]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]

theorem independent_event_count_exponential_bound
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (hind : iIndepFun (fun i => (E i).indicator (fun _ => (1 : ℝ))) P)
    (S : Finset ι) (θ : ℝ) :
    Integrable (fun ω => Real.exp (θ * ∑ i ∈ S, (E i).indicator (fun _ => (1 : ℝ)) ω)) P ∧
      (∫ ω, Real.exp (θ * ∑ i ∈ S, (E i).indicator (fun _ => (1 : ℝ)) ω) ∂P) ≤
        Real.exp ((Real.exp θ - 1) * ∑ i ∈ S, P.real (E i)) := by
  have h := independent_exponential_budget hind
    (fun i => measurable_const.indicator (hE i)) S θ
    (fun i => (Real.exp θ - 1) * P.real (E i))
    (fun i _ => (indicator_one_exponential_integral (hE i) θ).1)
    (fun i _ => (indicator_one_exponential_integral (hE i) θ).2.le)
  simpa only [Finset.mul_sum] using h

end KacFiniteMomentLimitSet
