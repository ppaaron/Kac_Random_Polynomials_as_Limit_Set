import KacFiniteMomentLimitSet.MainTheorem

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Topology

namespace KacSecondMomentLimitSet

def FiniteSecondMoment (ν : Measure ℝ) : Prop :=
  Integrable (fun x : ℝ => x ^ 2) ν

def Centered (ν : Measure ℝ) : Prop := (∫ x : ℝ, x ∂ν) = 0

def PositiveSecondMoment (ν : Measure ℝ) : Prop := 0 < ∫ x : ℝ, x ^ 2 ∂ν

def Standardized (ν : Measure ℝ) : Prop := KacFiniteMomentLimitSet.Standardized ν

noncomputable def d : ℝ := KacFiniteMomentLimitSet.Cstar

def InnerConclusion (ξ : ℕ → ℝ) : Prop :=
  Tendsto (KacLimitSet2611.normalizedRootCount ξ (Icc (-1) 1))
    atTop (𝓝 (1 / Real.pi))

def ExteriorConclusion (ξ : ℕ → ℝ) : Prop :=
  KacLimitSet2611.HasKacLimitInterval
    (KacLimitSet2611.normalizedRootCount ξ {x | 1 < |x|}) 0 d

def WholeLineConclusion (ξ : ℕ → ℝ) : Prop :=
  KacLimitSet2611.HasKacLimitInterval
    (KacLimitSet2611.normalizedRootCount ξ univ) (1 / Real.pi) (1 / Real.pi + d)

def FullConclusion (ξ : ℕ → ℝ) : Prop :=
  InnerConclusion ξ ∧ ExteriorConclusion ξ ∧ WholeLineConclusion ξ

/-- Exact target of Theorem 1.1 in the supplied finite-variance manuscript. -/
def PaperTheorem11 : Prop :=
  ∀ ν : Measure ℝ, IsProbabilityMeasure ν → Centered ν →
    FiniteSecondMoment ν → PositiveSecondMoment ν →
      ∀ᵐ ξ ∂KacLimitSet2611.iidCoefficientMeasure ν, FullConclusion ξ

theorem d_rate_one : KacLimitSet2611.kacRate d = 1 :=
  KacFiniteMomentLimitSet.Cstar_rate_one

theorem d_rate_unique (a : ℝ) : KacLimitSet2611.kacRate a = 1 ↔ a = d :=
  KacFiniteMomentLimitSet.Cstar_rate_unique a

theorem d_gt_mean : 1 / Real.pi < d := KacFiniteMomentLimitSet.Cstar_gt_C1

end KacSecondMomentLimitSet
