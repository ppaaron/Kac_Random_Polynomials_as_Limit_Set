import KacLimitSet2611.KacLimitIntervalTheorem
import KacLimitSet2611.KacWeakMomentTheorem

set_option autoImplicit false

/-! Exact objects and completion target for the 70-page supplied manuscript.
The target below is a proposition, not an asserted or assumed theorem. -/

open MeasureTheory Filter Set
open scoped Topology

namespace KacFiniteMomentLimitSet

noncomputable def C1 : ℝ := 1 / Real.pi
noncomputable def Cstar : ℝ := KacLimitSet2611.kacCriticalLevel
noncomputable def C2 : ℝ := C1 + Cstar

def Standardized (ν : Measure ℝ) : Prop :=
  (∫ x : ℝ, x ∂ν) = 0 ∧ (∫ x : ℝ, x ^ 2 ∂ν) = 1

def HasFinitePowerMoment (ν : Measure ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ Integrable (fun x : ℝ => |x| ^ (2 + δ)) ν

def WholeLineConclusion (ξ : ℕ → ℝ) : Prop :=
  KacLimitSet2611.HasKacLimitInterval
    (KacLimitSet2611.normalizedRootCount ξ univ) C1 C2

def ExteriorConclusion (ξ : ℕ → ℝ) : Prop :=
  KacLimitSet2611.HasKacLimitInterval
    (KacLimitSet2611.normalizedRootCount ξ {x | 1 < |x|}) 0 Cstar

/-- The precise new unconditional proof obligation, PDF Theorem 1.3.
No proof of this proposition is registered by this definition. -/
def PaperTheorem13 : Prop :=
  ∀ ν : Measure ℝ, IsProbabilityMeasure ν → Standardized ν → HasFinitePowerMoment ν →
    ∀ᵐ ξ ∂KacLimitSet2611.iidCoefficientMeasure ν, WholeLineConclusion ξ

theorem C1_pos : 0 < C1 := div_pos zero_lt_one Real.pi_pos

theorem Cstar_gt_C1 : C1 < Cstar := KacLimitSet2611.kacCriticalLevel_gt

theorem Cstar_pos : 0 < Cstar := C1_pos.trans Cstar_gt_C1

theorem C1_lt_C2 : C1 < C2 := by
  dsimp [C2]
  linarith [Cstar_pos]

theorem Cstar_rate_one : KacLimitSet2611.kacRate Cstar = 1 := by
  exact (KacLimitSet2611.kacRate_eq_one_iff _).mpr rfl

theorem Cstar_rate_unique (a : ℝ) :
    KacLimitSet2611.kacRate a = 1 ↔ a = Cstar :=
  KacLimitSet2611.kacRate_eq_one_iff a

end KacFiniteMomentLimitSet
