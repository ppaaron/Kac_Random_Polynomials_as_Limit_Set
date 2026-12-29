import KacLimitSet2611.WienerHopfNuclear
import KacLimitSet2611.PositiveSeriesTrace

/-! The exact infinite-dimensional positive trace of the interval operator.
Every Hilbert basis has an absolutely summable diagonal with sum L/pi. -/

open MeasureTheory Filter Finset InnerProductSpace
open scoped Topology

namespace KacLimitSet2611

theorem hasSum_whOperator_diagonal (L : ℝ) (hL : 0 ≤ L) {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (whWindowMeasure L))) :
    HasSum (fun i => inner ℝ (whOperator L (b i)) (b i)) (L/Real.pi) := by
  have hh := hasSum_diagonal_of_positive_rankOne_series b (whFeatureL2 L)
    (summable_whFeatureL2_energy L) (1/Real.pi) (by positivity) (whOperator L)
    (hasSum_whRankOneTerm L)
  rw [(hasSum_whFeatureL2_energy L hL).tsum_eq] at hh
  convert hh using 1
  ring

/-- The trace is defined using an actually existing Hilbert basis. The next results
prove summability and independence of this classical choice. -/
noncomputable def whOperatorTrace (L : ℝ) : ℝ :=
  let b := (exists_hilbertBasis ℝ (Lp ℝ 2 (whWindowMeasure L))).choose_spec.choose
  ∑' i, inner ℝ (whOperator L (b i)) (b i)

theorem whOperatorTrace_eq (L : ℝ) (hL : 0 ≤ L) : whOperatorTrace L = L/Real.pi :=
  (hasSum_whOperator_diagonal L hL _).tsum_eq

theorem whOperatorTrace_eq_basis (L : ℝ) (hL : 0 ≤ L) {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (whWindowMeasure L))) :
    whOperatorTrace L = ∑' i, inner ℝ (whOperator L (b i)) (b i) := by
  rw [whOperatorTrace_eq L hL, (hasSum_whOperator_diagonal L hL b).tsum_eq]

theorem summable_abs_whOperator_diagonal (L : ℝ) (hL : 0 ≤ L) {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (whWindowMeasure L))) :
    Summable (fun i => |inner ℝ (whOperator L (b i)) (b i)|) :=
  (hasSum_whOperator_diagonal L hL b).summable.abs

theorem sum_whOperator_diagonal_le (L : ℝ) (hL : 0 ≤ L) {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (whWindowMeasure L))) (s : Finset ι) :
    (∑ i ∈ s, inner ℝ (whOperator L (b i)) (b i)) ≤ L/Real.pi := by
  have hs := hasSum_whOperator_diagonal L hL b
  rw [← hs.tsum_eq]
  exact Summable.sum_le_tsum s (fun i _ => (whOperator_isPositive L).inner_nonneg_left (b i)) hs.summable

end KacLimitSet2611
