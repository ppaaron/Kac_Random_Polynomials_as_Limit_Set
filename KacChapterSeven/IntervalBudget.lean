import KacChapterSeven.IntervalDeviation
import KacChapterSeven.UniformCoupling

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def logHorizon (n : ℕ) := Real.log ((n:ℝ)+2)
def blockSlope (A : ℝ) (n : ℕ) := 2*Real.sqrt (8*A)*Real.sqrt (logHorizon n)
def blockOffset (A M : ℝ) (d n : ℕ) :=
  (2*M+256)*((d:ℝ)*logHorizon n) + blockSlope A n * Real.sqrt d

def IntervalControl (n : ℕ) (U E : ℝ) (x g : Path) :=
  ∀ i j : ℕ, i ≤ j → j ≤ n → |kacIntervalDifference x g i j| ≤ U + E * Real.sqrt (j-i:ℕ)

def failedInterval (M : ℝ) (n : ℕ) (U E : ℝ) := {z : Path × Path |
  (∀ i < n, |z.1 i - z.2 i| ≤ M * logHorizon n) ∧ ¬ IntervalControl n U E z.1 z.2}

theorem failedInterval_meas (M : ℝ) (n : ℕ) (U E : ℝ) :
    MeasurableSet (failedInterval M n U E) := by
  unfold failedInterval
  rw [Set.setOf_and]
  apply MeasurableSet.inter
  · simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le (by fun_prop) measurable_const
  · change MeasurableSet {z : Path × Path | IntervalControl n U E z.1 z.2}ᶜ
    apply MeasurableSet.compl
    simp only [IntervalControl,Set.setOf_forall]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le (by unfold kacIntervalDifference; fun_prop) measurable_const

theorem horizon_pos (n : ℕ) : 0 < logHorizon n := Real.log_pos (by
  linarith [Nat.cast_nonneg (α:=ℝ) n])

theorem constant_block_bound {d n i j : ℕ} (A M : ℝ) :
    (2*M+16/(1/16))*((d:ℝ)*Real.log ((n:ℝ)+2)) +
      (2*Real.sqrt (8*A))*Real.sqrt (Real.log ((n:ℝ)+2)*
        growingBlockIntervalVariance (fun _ => d) 1 n 0 i j) ≤
      blockOffset A M d n + blockSlope A n * Real.sqrt (j-i:ℕ) := by
  have hv : growingBlockIntervalVariance (fun _ => d) 1 n 0 i j = ((j-i:ℕ):ℝ)+d := by
    simp [growingBlockIntervalVariance,growingBlockStart_zero]
  have hh : Real.sqrt (((j-i:ℕ):ℝ)+d) ≤ Real.sqrt d + Real.sqrt (j-i:ℕ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) d),
      Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (j-i)),
      mul_nonneg (Real.sqrt_nonneg (d:ℝ)) (Real.sqrt_nonneg ((j-i:ℕ):ℝ))]
  rw [hv, Real.sqrt_mul (show 0 ≤ Real.log ((n:ℝ)+2) from (horizon_pos n).le),← mul_assoc (2*Real.sqrt _)]
  have hp : 0 ≤ blockSlope A n := by unfold blockSlope; positivity
  apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hh hp) _)
  unfold blockOffset logHorizon
  exact le_of_eq (by ring)

end KacChapterSeven
