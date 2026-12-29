import KacChapterSeven.Escape
import KacChapterSeven.OutwardReduction
import KacChapterSeven.InwardReduction
import KacChapterSeven.LayerReduction

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def LawAndEscape (ν : Measure ℝ) : Prop :=
  HeavyLaw ν ∧ ∀ K : ℝ,
    Tendsto (fun m => (iidCoefficientMeasure ν).real {x | |scaledSum m x| ≤ K}) atTop (𝓝 0)

/-- Unconditional results, including occurrence of every proposed
whole-line subsequential limit in the third example. -/
def ThreeConstructions : Prop :=
  LawAndEscape outwardLaw ∧
  (∀ L : ℝ, 30 ≤ L → (∃ m b, InwardParameters L m b) ∧
    ∀ m b, InwardParameters L m b →
      (∀ᵐ w ∂markSpaceLaw m, Summable (fun i => |markTerm b w i|)) ∧
      LawAndEscape (inwardLaw m b)) ∧
  (∃ h L, SparseParameters h L ∧
    (∀ᵐ w ∂layerSpaceLaw h L, ∀ᶠ s in atTop, w.2 s = 0) ∧
    LawAndEscape (sparseLaw h L) ∧ SmoothSymmetric (sparseLaw h L) ∧
    ∀ᵐ ξ ∂iidCoefficientMeasure (sparseLaw h L), CoversInterval ξ)

theorem three_constructions : ThreeConstructions := by
  refine ⟨⟨outward_heavy, heavyLaw_escape outward_heavy⟩,?_,?_⟩
  · intro L hL
    refine ⟨inward_parameters_exist L,fun m b hp => ?_⟩
    exact ⟨marks_abs_ae hp hL, inward_heavy hp hL,heavyLaw_escape (inward_heavy hp hL)⟩
  · obtain ⟨h,L,hp,hl,hs,hc⟩ := sparse_all_targets_exist
    exact ⟨h,L,hp,sparse_eventually_zero_full hp,⟨hl,heavyLaw_escape hl⟩,hs,hc⟩

/-- Conditional assembly. Each of the four hypotheses is an explicit
probabilistic estimate, not a declaration that it has been proved. -/
theorem theorem_1_4_of_estimates (hdown : LowerWindowEstimate) (hup : UpperWindowEstimate)
    (hin : InwardEstimates) (hlayer : UniformNextLayer) : Theorem14 :=
  ⟨example_one_of_windows hdown hup,example_two_of_estimates hin,example_three_of_C2 hlayer⟩

end KacChapterSeven
