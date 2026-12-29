import KacLimitSet2611.WienerHopfTrace
import KacLimitSet2611.WienerHopfCompact

/-! Certified finite-rank approximation: positive tails, exact tail trace,
and an operator-norm error bounded by a tail mass tending to zero. -/

open MeasureTheory Filter Finset InnerProductSpace
open scoped Topology

namespace KacLimitSet2611

theorem hasSum_whRankOneTerm_tail (L : ℝ) (N : ℕ) :
    HasSum (fun n => whRankOneTerm L (n+N)) (whOperator L-whFeatureSection L N) :=
  (hasSum_nat_add_iff' N).mpr (hasSum_whRankOneTerm L)

theorem hasSum_norm_whRankOneTerm_tail (L : ℝ) (hL : 0 ≤ L) (N : ℕ) :
    HasSum (fun n => ‖whRankOneTerm L (n+N)‖)
      (L/Real.pi-∑ n ∈ range N, ‖whRankOneTerm L n‖) :=
  (hasSum_nat_add_iff' N).mpr (hasSum_norm_whRankOneTerm L hL)

theorem whFeatureSection_error_bound (L : ℝ) (hL : 0 ≤ L) (N : ℕ) :
    ‖whOperator L-whFeatureSection L N‖ ≤ L/Real.pi-∑ n ∈ range N, ‖whRankOneTerm L n‖ :=
  (hasSum_whRankOneTerm_tail L N).norm_le_of_bounded
    (hasSum_norm_whRankOneTerm_tail L hL N) (fun _ => le_rfl)

theorem tendsto_whFeatureSection_tail_mass (L : ℝ) (hL : 0 ≤ L) :
    Tendsto (fun N => L/Real.pi-∑ n ∈ range N, ‖whRankOneTerm L n‖) atTop (𝓝 0) := by
  simpa only [sub_self] using
    (hasSum_norm_whRankOneTerm L hL).tendsto_sum_nat.const_sub (L/Real.pi)

theorem whFeatureSection_remainder_isPositive (L : ℝ) (N : ℕ) :
    (whOperator L-whFeatureSection L N).IsPositive := by
  apply (ContinuousLinearMap.isPositive_iff _).mpr
  constructor
  · exact (whOperator_isPositive L).isSymmetric.sub (whFeatureSection_isPositive L N).isSymmetric
  · intro f
    have hh := hasSum_rankOne_diagonal (fun n => whFeatureL2 L (n+N)) (1/Real.pi)
      (by positivity) (whOperator L-whFeatureSection L N) (hasSum_whRankOneTerm_tail L N) f
    exact hh.nonneg (fun n => mul_nonneg (by positivity) (sq_nonneg _))

theorem hasSum_whFeatureSection_remainder_diagonal (L : ℝ) (hL : 0 ≤ L) (N : ℕ) {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (whWindowMeasure L))) :
    HasSum (fun i => inner ℝ ((whOperator L-whFeatureSection L N) (b i)) (b i))
      (L/Real.pi-∑ n ∈ range N, ‖whRankOneTerm L n‖) := by
  have hs : Summable (fun n => ‖whFeatureL2 L (n+N)‖^2) :=
    (summable_nat_add_iff N).mpr (summable_whFeatureL2_energy L)
  have hv := hasSum_diagonal_of_positive_rankOne_series b (fun n => whFeatureL2 L (n+N))
    hs (1/Real.pi) (by positivity) (whOperator L-whFeatureSection L N) (hasSum_whRankOneTerm_tail L N)
  have hm : HasSum (fun n => (1/Real.pi)*‖whFeatureL2 L (n+N)‖^2)
      (L/Real.pi-∑ n ∈ range N, ‖whRankOneTerm L n‖) := by
    simpa only [norm_whRankOneTerm] using hasSum_norm_whRankOneTerm_tail L hL N
  rw [(hs.hasSum.mul_left (1/Real.pi)).unique hm] at hv
  exact hv

end KacLimitSet2611
