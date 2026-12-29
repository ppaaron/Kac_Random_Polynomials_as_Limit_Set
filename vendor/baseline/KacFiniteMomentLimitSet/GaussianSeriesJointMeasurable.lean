import KacFiniteMomentLimitSet.ComplexGaussianWeightedSeries

set_option autoImplicit false

open MeasureTheory ProbabilityTheory KacLimitSet2611 Filter Finset
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem complexGaussianWeightedSeries_joint_aestronglyMeasurable {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [IsProbabilityMeasure ν] (a : T → ℕ → ℂ)
    (ha : ∀ n, Measurable (fun t => a t n))
    (hSum : ∀ᵐ sample ∂gaussianCoefficientMeasure, ∀ t : T, Summable (fun n => a t n * (sample n : ℂ))) :
    AEStronglyMeasurable (fun p : T × (ℕ → ℝ) => complexGaussianWeightedSeries (a p.1) p.2)
      (ν.prod gaussianCoefficientMeasure) := by
  let S (N : ℕ) (p : T × (ℕ → ℝ)) : ℂ := ∑ n ∈ range N, a p.1 n * (p.2 n : ℂ)
  have hPartial (N : ℕ) : Measurable (S N) :=
    Finset.measurable_sum _ (fun n _ => ((ha n).comp measurable_fst).mul
      (Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply n).comp measurable_snd)))
  have hProject := (measurePreserving_snd (μ := ν) (ν := gaussianCoefficientMeasure)).quasiMeasurePreserving.ae hSum
  apply aestronglyMeasurable_of_tendsto_ae atTop (fun N => (hPartial N).aestronglyMeasurable)
  filter_upwards [hProject] with p hp
  exact (hp p.1).hasSum.tendsto_sum_nat

end KacFiniteMomentLimitSet
