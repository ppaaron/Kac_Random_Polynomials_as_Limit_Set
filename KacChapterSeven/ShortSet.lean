import KacChapterSeven.OuterSections

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def signedCell (n : ℕ) (σ : Bool → ℝ) (y : ℝ) (s : RowIndex) (ξ : Path) :=
  shallowLogRootCount (fun i => (σ s.1)^i*ξ i) n (gridTime y s)

def shortSet (n : ℕ) (σ : Bool → ℝ) (y δ ρ : ℝ) (F : Finset RowIndex) :=
  {ξ : Path | ∃ S ⊆ F, (S.card:ℝ)*Real.log (Real.log n) ≤ δ*Real.log n ∧
    ρ*Real.log n ≤ ∑ s ∈ S, (signedCell n σ y s ξ:ℝ)}

theorem signedCell_meas (n : ℕ) (σ : Bool → ℝ) (y : ℝ) (s : RowIndex) :
    Measurable (signedCell n σ y s) :=
  (measurable_shallowLogRootCount n _).comp (measurable_pi_lambda _ fun i =>
    measurable_const.mul (measurable_pi_apply i))

theorem shortSet_meas (n : ℕ) (σ : Bool → ℝ) (y δ ρ : ℝ) (F : Finset RowIndex) :
    MeasurableSet (shortSet n σ y δ ρ F) := by
  simp only [shortSet,setOf_exists,setOf_and]
  exact MeasurableSet.iUnion fun S => (MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter (measurableSet_le measurable_const
      (Finset.measurable_sum _ fun s _ => (measurable_of_countable (fun i : ℕ => (i:ℝ))).comp (signedCell_meas n σ y s))))

theorem split_signedCell {m b : Path} {L A : ℝ} {n : ℕ} {z : MarkTable}
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hv : validMarks (byLayer z))
    (ha : z ∉ advanceFailure m n A) (x : MarkTable) (σ : Bool → ℝ) (y : ℝ) (s : RowIndex) :
    signedCell n σ y s (byDegree b (splitTable m (x,z))) =
      gridRoots m b (earlyPart m b (tableLimit A n) z) σ n y s x := by
  rw [signedCell,gridRoots,←restored_signed,shallowLogRootCount,shallowLogRootCount]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  rw [split_coefficients_eval hp hL hv ha x (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

end KacChapterSeven
