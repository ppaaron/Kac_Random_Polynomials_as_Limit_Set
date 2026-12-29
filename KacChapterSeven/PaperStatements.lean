import KacChapterSeven.Laws
import KacSecondMomentLimitSet.PaperStatements

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611
open KacSecondMomentLimitSet (d InnerConclusion WholeLineConclusion)

/-- One-sided endpoint bounds using arbitrarily late visits. This includes
the unbounded-above case for the upper limit, where real limsup defaults to zero. -/
def OutwardRoots (ξ : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (∃ᶠ n in atTop, normalizedRootCount ξ univ n < 1 / (2 * π) + ε) ∧
    (∃ᶠ n in atTop, 1 / π + d + 1 / 10^8 - ε < normalizedRootCount ξ univ n)

/-- Explicit boundedness protects the use of real liminf and limsup. -/
def InwardRoots (ξ : ℕ → ℝ) : Prop :=
  let R := normalizedRootCount ξ univ
  IsBoundedUnder (· ≤ ·) atTop R ∧
  1 / π < liminf R atTop ∧ liminf R atTop ≤ limsup R atTop ∧
    limsup R atTop < 1 / π + d

def PreservedRoots (ξ : ℕ → ℝ) : Prop :=
  InnerConclusion ξ ∧ WholeLineConclusion ξ

/-- Theorem 1.4(i), with the precise density from the paper. -/
def ExampleOne : Prop :=
  HeavyLaw outwardLaw ∧ ∀ᵐ ξ ∂iidCoefficientMeasure outwardLaw, OutwardRoots ξ

/-- Theorem 1.4(ii). Existence of the parameters is part of the goal. -/
def ExampleTwo : Prop :=
  ∀ᶠ L : ℝ in atTop, (∃ m b, InwardParameters L m b) ∧
    ∀ m b, InwardParameters L m b →
      (∀ᵐ w ∂markSpaceLaw m, Summable (fun i => |markTerm b w i|)) ∧
      HeavyLaw (inwardLaw m b) ∧
      ∀ᵐ ξ ∂iidCoefficientMeasure (inwardLaw m b), InwardRoots ξ

/-- Theorem 1.4(iii). The same sequences must provide both the law and the root limits. -/
def ExampleThree : Prop :=
  ∃ h L, SparseParameters h L ∧
    (∀ᵐ w ∂layerSpaceLaw h L, ∀ᶠ s in atTop, w.2 s = 0) ∧
    HeavyLaw (sparseLaw h L) ∧ SmoothSymmetric (sparseLaw h L) ∧
    ∀ᵐ ξ ∂iidCoefficientMeasure (sparseLaw h L), PreservedRoots ξ

def Theorem14 : Prop := ExampleOne ∧ ExampleTwo ∧ ExampleThree

theorem critical_constant : 1 / π < d ∧ ∀ a, kacRate a = 1 ↔ a = d :=
  ⟨KacSecondMomentLimitSet.d_gt_mean, KacSecondMomentLimitSet.d_rate_unique⟩

end KacChapterSeven
