import KacSecondMomentLimitSet.SecondMomentBasics
import KacSecondMomentLimitSet.AmplitudeCostBound
import KacFiniteMomentLimitSet.CappedMeanBudget
import KacFiniteMomentLimitSet.GrowingCutOutlierCount

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset Set KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem amplitudeThreshold_eq_outlierThreshold (L : ℝ) (i : ℕ) :
    amplitudeThreshold L i = KacFiniteMomentLimitSet.outlierThreshold L i :=
  (KacFiniteMomentLimitSet.outlierThreshold_eq_sqrt L i).symm

theorem outlier_coordinate_probability_sum_le_second
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {L : ℝ}
    (hL : 0 < L) (hM : FiniteSecondMoment ν) (N : ℕ) :
    (∑ i ∈ range N, (iidCoefficientMeasure ν).real
      {ξ | KacFiniteMomentLimitSet.outlierThreshold L i < |ξ i|}) ≤
        (∫ x : ℝ, x ^ 2 ∂ν) / L ^ 2 := by
  have hOne (i : ℕ) : (iidCoefficientMeasure ν).real
      {ξ | KacFiniteMomentLimitSet.outlierThreshold L i < |ξ i|} =
        ν.real {x : ℝ | KacFiniteMomentLimitSet.outlierThreshold L i < |x|} := by
    have hMeas : MeasurableSet {x : ℝ | KacFiniteMomentLimitSet.outlierThreshold L i < |x|} :=
      measurableSet_lt measurable_const measurable_id.abs
    have hLaw := iidCoefficient_hasLaw ν i
    calc
      _ = ((iidCoefficientMeasure ν).map (fun ξ : ℕ → ℝ => ξ i)).real
          {x : ℝ | KacFiniteMomentLimitSet.outlierThreshold L i < |x|} :=
        (map_measureReal_apply (measurable_pi_apply i : Measurable (fun ξ : ℕ → ℝ => ξ i)) hMeas).symm
      _ = _ := by rw [hLaw.map_eq]
  simp_rw [hOne]
  exact KacFiniteMomentLimitSet.finite_outlier_tail_probability_sum_le_second hL hM N

theorem second_moment_outlier_count_exponential_bound
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {L θ : ℝ}
    (hL : 0 < L) (hM : FiniteSecondMoment ν) (hθ : 0 ≤ θ) (n : ℕ) :
    Integrable (fun ξ => Real.exp (θ *
        ((KacFiniteMomentLimitSet.finiteOutlierIndices (KacFiniteMomentLimitSet.outlierThreshold L) n ξ).card : ℝ)))
      (iidCoefficientMeasure ν) ∧
    mgf (fun ξ => ((KacFiniteMomentLimitSet.finiteOutlierIndices
        (KacFiniteMomentLimitSet.outlierThreshold L) n ξ).card : ℝ)) (iidCoefficientMeasure ν) θ ≤
      Real.exp ((Real.exp θ - 1) * (∫ x : ℝ, x ^ 2 ∂ν) / L ^ 2) := by
  classical
  let P := iidCoefficientMeasure ν
  let E (i : ℕ) := {ξ : ℕ → ℝ | KacFiniteMomentLimitSet.outlierThreshold L i < |ξ i|}
  let e (i : ℕ) := {x : ℝ | KacFiniteMomentLimitSet.outlierThreshold L i < |x|}
  have he (i : ℕ) : MeasurableSet (e i) := measurableSet_lt measurable_const measurable_id.abs
  have hE (i : ℕ) : MeasurableSet (E i) := measurableSet_lt measurable_const (measurable_pi_apply i).abs
  have hInd : iIndepFun (fun i => (E i).indicator (fun _ => (1 : ℝ))) P := by
    have h := (iidCoefficient_independent ν).comp (fun i => (e i).indicator (fun _ => (1 : ℝ)))
      (fun i => measurable_const.indicator (he i))
    convert h using 1
  have hCount (ξ : ℕ → ℝ) : ((KacFiniteMomentLimitSet.finiteOutlierIndices
      (KacFiniteMomentLimitSet.outlierThreshold L) n ξ).card : ℝ) =
      ∑ i ∈ range (n + 1), (E i).indicator (fun _ => (1 : ℝ)) ξ := by
    simp only [KacFiniteMomentLimitSet.finiteOutlierIndices, Finset.card_eq_sum_ones,
      Finset.sum_filter, Nat.cast_sum, Set.indicator_apply, Set.mem_setOf_eq, E] <;> push_cast <;> rfl
  have hBound := KacFiniteMomentLimitSet.independent_event_count_exponential_bound E hE hInd (range (n + 1)) θ
  simp_rw [← hCount] at hBound
  refine ⟨hBound.1, hBound.2.trans (Real.exp_le_exp.mpr ?_)⟩
  have hPos : 0 ≤ Real.exp θ - 1 := sub_nonneg.mpr (Real.one_le_exp hθ)
  have h := mul_le_mul_of_nonneg_left (outlier_coordinate_probability_sum_le_second hL hM (n + 1)) hPos
  simpa only [mul_div_assoc, E, P] using h

theorem second_moment_outlier_count_chernoff
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {L : ℝ}
    (hL : 1 ≤ L) (hM : FiniteSecondMoment ν) (n : ℕ) (v : ℝ) :
    (iidCoefficientMeasure ν).real {ξ | v ≤
      ((KacFiniteMomentLimitSet.finiteOutlierIndices (KacFiniteMomentLimitSet.outlierThreshold L) n ξ).card : ℝ)} ≤
        Real.exp ((∫ x : ℝ, x ^ 2 ∂ν) - v * Real.log L) := by
  let θ := Real.log L
  let M := ∫ x : ℝ, x ^ 2 ∂ν
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hθ : 0 ≤ θ := Real.log_nonneg hL
  have hMoment := second_moment_outlier_count_exponential_bound hLpos hM hθ n
  have hTail := measure_ge_le_exp_mul_mgf
    (X := fun ξ => ((KacFiniteMomentLimitSet.finiteOutlierIndices
      (KacFiniteMomentLimitSet.outlierThreshold L) n ξ).card : ℝ)) v hθ hMoment.1
  have hExp : Real.exp θ / L ^ 2 ≤ 1 := by
    rw [show Real.exp θ = L by exact Real.exp_log hLpos]
    apply (div_le_one (sq_pos_of_pos hLpos)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hL) hLpos.le]
  have hMpos : 0 ≤ M := second_moment_nonneg
  have hExponent : (Real.exp θ - 1) * M / L ^ 2 ≤ M := by
    have h := mul_le_mul_of_nonneg_right hExp hMpos
    have hNonneg : 0 ≤ M / L ^ 2 := div_nonneg hMpos (sq_nonneg L)
    calc
      _ = (Real.exp θ / L ^ 2) * M - M / L ^ 2 := by ring
      _ ≤ _ := by linarith only [h, hNonneg]
  calc
    _ ≤ Real.exp (-θ * v) * _ := hTail
    _ ≤ Real.exp (-θ * v) * Real.exp ((Real.exp θ - 1) * M / L ^ 2) :=
      mul_le_mul_of_nonneg_left hMoment.2 (Real.exp_pos _).le
    _ ≤ Real.exp (-θ * v) * Real.exp M :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExponent) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; dsimp only [θ, M]; congr 1; ring

end KacSecondMomentLimitSet
