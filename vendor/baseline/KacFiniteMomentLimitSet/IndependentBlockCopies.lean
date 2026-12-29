import KacFiniteMomentLimitSet.IndependentRowSplicing
import KacFiniteMomentLimitSet.ParityBlockOwners
import KacFiniteMomentLimitSet.CommonPathCouplings

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Finset KacLimitSet2611

namespace KacFiniteMomentLimitSet

def paritySplicedPath {Ω : Type*} (r : ℕ) (X : Ω → ℕ → ℝ) (ω : ℕ → Ω) (i : ℕ) : ℝ :=
  X (ω (parityDyadicBlock r (parityCoefficientOwner r i))) i

theorem paritySplicedPath_preserving
    {Ω : Type*} [MeasurableSpace Ω] {R : Measure Ω} [IsProbabilityMeasure R]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (X : Ω → ℕ → ℝ) (hX : MeasurePreserving X R (iidCoefficientMeasure ν)) (r : ℕ) :
    MeasurePreserving (paritySplicedPath r X) (Measure.infinitePi (fun _ : ℕ => R)) (iidCoefficientMeasure ν) := by
  exact independent_row_splice_preserving (fun _ : ℕ => R) (fun _ => X) (fun _ => hX)
    (fun i => parityDyadicBlock r (parityCoefficientOwner r i))

theorem paritySplicedPath_agrees_on_block {Ω : Type*}
    (r j : ℕ) (X : Ω → ℕ → ℝ) (ω : ℕ → Ω) (i : ℕ)
    (hi : i ∈ Finset.Ico (2 ^ (parityDyadicBlock r j - 1)) (2 * 2 ^ parityDyadicBlock r j)) :
    paritySplicedPath r X ω i = X (ω (parityDyadicBlock r j)) i := by
  simp only [paritySplicedPath, parityCoefficientOwner_of_window r j i hi]

theorem independent_copy_maps
    {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (R : Measure Ω) [IsProbabilityMeasure R]
    (G : ℕ → Ω → Γ) (hG : ∀ b, Measurable (G b)) :
    iIndepFun (fun b (ω : ℕ → Ω) => G b (ω b)) (Measure.infinitePi (fun _ : ℕ => R)) :=
  iIndepFun_infinitePi (P := fun _ : ℕ => R) (X := G) hG

theorem copy_map_preserving
    {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {R : Measure Ω} [IsProbabilityMeasure R] {μ : Measure Γ}
    (G : ℕ → Ω → Γ) (hG : ∀ b, MeasurePreserving (G b) R μ) (b : ℕ) :
    MeasurePreserving (fun ω : ℕ → Ω => G b (ω b)) (Measure.infinitePi (fun _ : ℕ => R)) μ :=
  (hG b).comp (measurePreserving_eval_infinitePi (fun _ : ℕ => R) b)

end KacFiniteMomentLimitSet
