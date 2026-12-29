import KacFiniteMomentLimitSet.MomentReduction
import KacLimitSet2611.KacSignAllDegreeMultiplicity

set_option autoImplicit false

/-! Matches the new PDF numbering to the frozen previous project.
In particular the previous Corollary 1.3 becomes Corollary 1.4 here;
it is not the new finite-moment Theorem 1.3. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace KacFiniteMomentLimitSet

theorem paper_theorem_1_1
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hStd : Standardized ν) (hM : HasFinitePowerMoment ν) :
    ∀ᵐ ξ ∂KacLimitSet2611.iidCoefficientMeasure ν,
      liminf (KacLimitSet2611.normalizedRootCount ξ univ) atTop = C1 ∧
      liminf (KacLimitSet2611.normalizedRootCount ξ {x | 1 < |x|}) atTop = 0 ∧
      ENNReal.ofReal (2 / Real.pi) ≤
        limsup (fun n => ENNReal.ofReal (KacLimitSet2611.normalizedRootCount ξ univ n)) atTop ∧
      ¬ ∃ c : ℝ, Tendsto (KacLimitSet2611.normalizedRootCount ξ univ) atTop (𝓝 c) := by
  obtain ⟨δ, hδ, hM⟩ := hM
  filter_upwards [KacLimitSet2611.iidKac_theorem_one_one hStd.1
    (by rw [hStd.2]; norm_num) hδ hM] with ξ hξ
  exact ⟨hξ.1, hξ.2.1, hξ.2.2⟩

theorem paper_theorem_1_2
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hStd : Standardized ν) (hE : KacLimitSet2611.HasAbsoluteExponentialMoment ν) :
    ∀ᵐ ξ ∂KacLimitSet2611.iidCoefficientMeasure ν,
      WholeLineConclusion ξ ∧ ExteriorConclusion ξ :=
  KacLimitSet2611.iidKac_theorem_one_two hE hStd.1 hStd.2

theorem finiteMoment_inner_strong_law
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hStd : Standardized ν) (hM : HasFinitePowerMoment ν) :
    ∀ᵐ ξ ∂KacLimitSet2611.iidCoefficientMeasure ν,
      Tendsto (KacLimitSet2611.normalizedRootCount ξ (Icc (-1) 1)) atTop (𝓝 C1) := by
  obtain ⟨δ, hδ, hM⟩ := hM
  exact KacLimitSet2611.iidKac_ae_inner_strong_law_of_finite_absolute_moment
    hStd.1 hStd.2 hδ hM

theorem paper_corollary_1_4
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hp : ν {1} = 1 / 2) (hn : ν {-1} = 1 / 2) :
    ∀ᵐ ξ ∂KacLimitSet2611.iidCoefficientMeasure ν,
      (WholeLineConclusion ξ ∧ ExteriorConclusion ξ) ∧
      (KacLimitSet2611.HasKacLimitInterval
        (KacLimitSet2611.normalizedRootCountWithMultiplicity ξ univ) C1 C2 ∧
       KacLimitSet2611.HasKacLimitInterval
        (KacLimitSet2611.normalizedRootCountWithMultiplicity ξ {x | 1 < |x|}) 0 Cstar) :=
  KacLimitSet2611.iidKac_corollary_one_three hp hn

end KacFiniteMomentLimitSet
