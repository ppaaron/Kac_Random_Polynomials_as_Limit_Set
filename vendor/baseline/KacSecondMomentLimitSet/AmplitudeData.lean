import KacSecondMomentLimitSet.OutlierCount
import KacFiniteMomentLimitSet.OutlierAmplitude
import KacFiniteMomentLimitSet.CappedFillOutlierData

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem amplitudeCost_nonnegative {L : ℝ} (hL : 0 < L) (i : ℕ) (x : ℝ) :
    0 ≤ amplitudeCost L i x :=
  outlierCost_nonnegative (by norm_num) (amplitudeThreshold_pos hL i) x

theorem amplitudeCost_ge_one {L : ℝ} (hL : 0 < L) (i : ℕ) (x : ℝ)
    (hx : outlierThreshold L i < |x|) : 1 ≤ amplitudeCost L i x := by
  dsimp only [amplitudeCost]
  rw [amplitudeThreshold_eq_outlierThreshold, outlierCost, if_pos hx]
  have hLog := Real.log_nonneg ((one_le_div (outlierThreshold_pos hL i)).mpr hx.le)
  linarith only [hLog]

theorem amplitudeCost_amplitude {L : ℝ} (hL : 0 < L) (i : ℕ) (x : ℝ) :
    |x| ≤ L * Real.sqrt ((i : ℝ) + 1) * Real.exp (amplitudeCost L i x) :=
  abs_le_threshold_mul_exp_outlierCost (by norm_num) (amplitudeThreshold_pos hL i) x

theorem outlier_card_le_amplitude_budget {L : ℝ} (hL : 0 < L) (n : ℕ) (ξ : ℕ → ℝ) :
    ((finiteOutlierIndices (outlierThreshold L) n ξ).card : ℝ) ≤
      ∑ i ∈ range (n + 1), amplitudeCost L i (ξ i) := by
  classical
  let J := finiteOutlierIndices (outlierThreshold L) n ξ
  calc
    _ = ∑ _i ∈ J, (1 : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    _ ≤ ∑ i ∈ J, amplitudeCost L i (ξ i) := Finset.sum_le_sum
      (fun i hi => amplitudeCost_ge_one hL i (ξ i) (Finset.mem_filter.mp hi).2)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _hi _hnot => amplitudeCost_nonnegative hL i (ξ i))

theorem capped_fill_amplitude_data_preserved
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (L : ℝ)
    (hMass : ∀ i, ν (truncationSet (outlierThreshold L i)) ≠ 0) :
    ∀ᵐ z ∂cappedRowMeasure ν (outlierThreshold L),
      (fun i => amplitudeCost L i (cappedFilledRow (outlierThreshold L) z i)) =
        (fun i => amplitudeCost L i (z.1 i)) ∧
      ∀ n, finiteOutlierIndices (outlierThreshold L) n (cappedFilledRow (outlierThreshold L) z) =
        finiteOutlierIndices (outlierThreshold L) n z.1 := by
  filter_upwards [capped_row_flags_and_cost_preserved hMass] with z hz
  constructor
  · funext i
    simpa only [amplitudeCost, amplitudeThreshold_eq_outlierThreshold] using (hz i).2.2 1
  · intro n
    ext i
    simp only [finiteOutlierIndices, Finset.mem_filter]
    exact and_congr Iff.rfl (hz i).1

theorem capped_fill_amplitude_predicate_invariant
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (L : ℝ)
    (hMass : ∀ i, ν (truncationSet (outlierThreshold L i)) ≠ 0)
    (n : ℕ) (Q : Finset ℕ → (ℕ → ℝ) → Prop) :
    ∀ᵐ z ∂cappedRowMeasure ν (outlierThreshold L),
      Q (finiteOutlierIndices (outlierThreshold L) n (cappedFilledRow (outlierThreshold L) z))
        (fun i => amplitudeCost L i (cappedFilledRow (outlierThreshold L) z i)) ↔
      Q (finiteOutlierIndices (outlierThreshold L) n z.1) (fun i => amplitudeCost L i (z.1 i)) := by
  filter_upwards [capped_fill_amplitude_data_preserved L hMass] with z hz
  rw [hz.1, hz.2 n]

end KacSecondMomentLimitSet
