import KacSecondMomentLimitSet.SecondMomentExteriorFrequentlyNear
import KacFiniteMomentLimitSet.SelectedSubsequenceLimits

set_option autoImplicit false

open MeasureTheory Filter Set KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

theorem second_moment_exterior_cluster_point {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hM : FiniteSecondMoment ν) (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x^2 ∂ν) = 1)
    {a : ℝ} (ha : 0 < a) (ha₁ : a < kacCriticalLevel) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, MapClusterPt a atTop (normalizedRootCount ξ {x | 1 < |x|}) := by
  have hAll := ae_all_iff.mpr (fun k : ℕ => second_moment_exterior_frequently_near hM hMean hSecond ha ha₁
    (show 0 < 1/((k : ℝ)+1) by positivity))
  filter_upwards [hAll] with ξ hξ
  have hNear : ∀ ε > 0, ∃ᶠ n : ℕ in atTop, n ∈ (univ : Set ℕ) ∧
      |normalizedRootCount ξ {x | 1 < |x|} n-a| < ε := by
    intro ε hε
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
    exact (hξ k).mono (fun n hn => ⟨Set.mem_univ _,hn.trans hk⟩)
  obtain ⟨φ,hφ,hMem,hLim⟩ := subsequence_limit_along_of_frequently_near hNear
  exact hLim.mapClusterPt.of_comp hφ.tendsto_atTop

end KacSecondMomentLimitSet
