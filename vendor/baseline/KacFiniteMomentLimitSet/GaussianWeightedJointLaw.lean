import KacFiniteMomentLimitSet.GaussianWeightedSeries

set_option autoImplicit false

open MeasureTheory ProbabilityTheory KacLimitSet2611 Filter Finset
open scoped BigOperators Topology

namespace KacFiniteMomentLimitSet

theorem gaussianWeightedSeriesL2_linearCombination {ι : Type*} [Fintype ι]
    (a : ι → ℕ → ℝ) (ha : ∀ i, Summable (fun n => |a i n|)) (c : ι → ℝ) :
    HasGaussianLaw (fun ω => ∑ i, c i * gaussianWeightedSeriesL2 (a i) ω) gaussianCoefficientMeasure := by
  let Y (N : ℕ) : Lp ℝ 2 gaussianCoefficientMeasure :=
    ∑ i, c i • ∑ n ∈ range N, a i n • gaussianCoefficientL2 n
  have hGaussian (N : ℕ) : HasGaussianLaw (Y N) gaussianCoefficientMeasure := by
    have hEq : Y N = ∑ n ∈ range N, (∑ i, c i * a i n) • gaussianCoefficientL2 n := by
      dsimp only [Y]
      simp_rw [smul_sum, smul_smul, Finset.sum_smul]
      exact sum_comm
    rw [hEq]
    exact gaussianL2_range_sum gaussianCoefficientL2 gaussianCoefficientL2_gaussian gaussianCoefficientL2_independent _ N
  have hLimit : Tendsto Y atTop (𝓝 (∑ i, c i • gaussianWeightedSeriesL2 (a i))) :=
    tendsto_finset_sum univ (fun i _ => (gaussianWeightedSeriesL2_summable (ha i)).hasSum.tendsto_sum_nat.const_smul (c i))
  exact (gaussianL2_limit hGaussian hLimit).congr (l2_weighted_finset_sum_ae univ c (fun i => gaussianWeightedSeriesL2 (a i)))

theorem gaussianWeightedSeriesL2_finiteJoint {ι : Type*} [Fintype ι]
    (a : ι → ℕ → ℝ) (ha : ∀ i, Summable (fun n => |a i n|)) :
    HasGaussianLaw (fun ω i => gaussianWeightedSeriesL2 (a i) ω) gaussianCoefficientMeasure :=
  gaussian_pi_of_linearCombinations (fun i => gaussianWeightedSeriesL2 (a i))
    (fun i => (Lp.memLp (gaussianWeightedSeriesL2 (a i))).aemeasurable)
    (fun c => gaussianWeightedSeriesL2_linearCombination a ha c)

end KacFiniteMomentLimitSet
