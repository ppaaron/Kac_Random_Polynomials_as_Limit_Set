import KacSecondMomentLimitSet.AmplitudeBudget

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem forward_amplitude_budget_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {L : ℝ}
    (hL : 0 < L) (hM : FiniteSecondMoment ν) (n : ℕ) (u : ℝ) :
    (iidCoefficientMeasure ν).real
      {ξ | u ≤ ∑ i ∈ range (n + 1), amplitudeCost L i (ξ i)} ≤
      Real.exp ((2 * Real.exp 1 / L ^ 2) * (∫ x : ℝ, x ^ 2 ∂ν)) * Real.exp (-u) := by
  let X (ξ : ℕ → ℝ) := ∑ i ∈ range (n + 1), amplitudeCost L i (ξ i)
  have h := finite_second_moment_amplitude_budget hL hM (n + 1)
  have hI : Integrable (fun ξ => Real.exp (1 * X ξ)) (iidCoefficientMeasure ν) := by
    simpa only [one_mul] using h.1
  have hTail := measure_ge_le_exp_mul_mgf (X := X) u (by norm_num : (0 : ℝ) ≤ 1) hI
  simp only [neg_one_mul] at hTail
  have hMGF : mgf X (iidCoefficientMeasure ν) 1 ≤
      Real.exp ((2 * Real.exp 1 / L ^ 2) * (∫ x : ℝ, x ^ 2 ∂ν)) := by
    simpa only [mgf, one_mul, X] using h.2
  exact hTail.trans (by nlinarith only [hMGF, Real.exp_pos (-u)])

end KacSecondMomentLimitSet
