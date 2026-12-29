import KacSecondMomentLimitSet.AmplitudeData

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Finset Set KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators Topology

namespace KacSecondMomentLimitSet

theorem ae_eventually_amplitudeCost_zero
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {L : ℝ}
    (hL : 0 < L) (hM : FiniteSecondMoment ν) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∃ N : ℕ, ∀ i ≥ N, amplitudeCost L i (ξ i) = 0 := by
  let E (i : ℕ) := {ξ : ℕ → ℝ | outlierThreshold L i < |ξ i|}
  have hs : Summable (fun i => (iidCoefficientMeasure ν).real (E i)) :=
    summable_of_sum_range_le (fun _ => measureReal_nonneg)
      (outlier_coordinate_probability_sum_le_second hL hM)
  filter_upwards [ae_eventually_notMem_of_summable_measureReal hs] with ξ hξ
  obtain ⟨N, hN⟩ := eventually_atTop.mp hξ
  refine ⟨N, ?_⟩
  intro i hi
  have hNot : ¬outlierThreshold L i < |ξ i| := hN i hi
  dsimp only [amplitudeCost]
  rw [amplitudeThreshold_eq_outlierThreshold, outlierCost, if_neg hNot]

theorem ae_forward_amplitude_budget_bounded
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {L : ℝ}
    (hL : 0 < L) (hM : FiniteSecondMoment ν) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∃ B ≥ (0 : ℝ), ∀ n : ℕ,
      (∑ i ∈ range n, amplitudeCost L i (ξ i)) ≤ B := by
  classical
  filter_upwards [ae_eventually_amplitudeCost_zero hL hM] with ξ hξ
  obtain ⟨N, hN⟩ := hξ
  refine ⟨∑ i ∈ range N, amplitudeCost L i (ξ i),
    sum_nonneg (fun i _ => amplitudeCost_nonnegative hL i (ξ i)), ?_⟩
  intro n
  have hEq : (∑ i ∈ range n, amplitudeCost L i (ξ i)) =
      ∑ i ∈ (range n).filter (fun i => i < N), amplitudeCost L i (ξ i) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro i hi
    by_cases h : i < N
    · rw [if_pos h]
    · rw [if_neg h, hN i (by omega)]
  rw [hEq]
  apply sum_le_sum_of_subset_of_nonneg
    (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
    (fun i _ _ => amplitudeCost_nonnegative hL i (ξ i))

theorem ae_square_root_coefficient_envelope
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∃ C > (0 : ℝ), ∀ i : ℕ,
      |ξ i| ≤ C * Real.sqrt ((i : ℝ) + 1) := by
  filter_upwards [ae_forward_amplitude_budget_bounded zero_lt_one hM] with ξ hξ
  obtain ⟨B, hB, hBound⟩ := hξ
  refine ⟨Real.exp B, Real.exp_pos _, ?_⟩
  intro i
  have hCost : amplitudeCost 1 i (ξ i) ≤ B :=
    (single_le_sum (fun j _ => amplitudeCost_nonnegative zero_lt_one j (ξ j)) (mem_range.mpr (Nat.lt_succ_self i))).trans (hBound (i + 1))
  have hAmp := amplitudeCost_amplitude zero_lt_one i (ξ i)
  have hExp := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hCost) (Real.sqrt_nonneg ((i : ℝ) + 1))
  nlinarith only [hAmp, hExp]

end KacSecondMomentLimitSet
