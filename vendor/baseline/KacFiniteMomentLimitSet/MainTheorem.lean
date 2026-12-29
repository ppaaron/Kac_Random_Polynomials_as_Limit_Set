import KacFiniteMomentLimitSet.FiniteMomentSelectedDegreeTransfer
import KacFiniteMomentLimitSet.FiniteMomentExteriorUpper

set_option autoImplicit false

/-! PDF Theorem 1.3 under a finite absolute moment of order strictly above two.
The exterior upper control and the selected-degree transfer used in the abstract
reduction are both established from the stated moment hypotheses. -/

open MeasureTheory

namespace KacFiniteMomentLimitSet

/-- The full whole-line and exterior conclusions on one event of probability one. -/
theorem paper_theorem_1_3
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hStd : Standardized ν) (hM : HasFinitePowerMoment ν) :
    ∀ᵐ ξ ∂KacLimitSet2611.iidCoefficientMeasure ν,
      WholeLineConclusion ξ ∧ ExteriorConclusion ξ := by
  exact paper_theorem_1_3_of_upper_and_transfer hStd hM
    (finite_moment_exterior_upper_control hStd hM)
    (finite_moment_gaussian_selected_degree_transfer hStd hM)

theorem paper_theorem_1_3_verified : PaperTheorem13 := by
  intro ν hProb hStd hM
  letI : IsProbabilityMeasure ν := hProb
  exact (paper_theorem_1_3 hStd hM).mono (fun _ h => h.1)

/-- An expanded statement with an explicit positive moment increment. -/
theorem finite_two_add_epsilon_moment_limit_sets
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {ε : ℝ}
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (hε : 0 < ε) (hMoment : Integrable (fun x : ℝ => |x| ^ (2 + ε)) ν) :
    ∀ᵐ ξ ∂KacLimitSet2611.iidCoefficientMeasure ν,
      KacLimitSet2611.HasKacLimitInterval
        (KacLimitSet2611.normalizedRootCount ξ Set.univ)
        (1 / Real.pi) (1 / Real.pi + Cstar) ∧
      KacLimitSet2611.HasKacLimitInterval
        (KacLimitSet2611.normalizedRootCount ξ {x | 1 < |x|}) 0 Cstar := by
  exact paper_theorem_1_3 ⟨hMean, hSecond⟩ ⟨ε, hε, hMoment⟩

end KacFiniteMomentLimitSet
