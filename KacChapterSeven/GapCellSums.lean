import KacChapterSeven.ClockStability
import KacLimitSet2611.GaussianCenteredPartition

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def cellCount (L : ℝ) (z : GapWorld) (i : GapLabels) (j : ℕ) :=
  gaussianIntervalZeroCount (cellStart L i.1 j) (cellStart L i.1 j+1) (gapRef i z)

def gapChain (L : ℝ) (z : GapWorld) :=
  ∀ i : GapLabels, (∑ j ∈ Finset.range (gapCells L i.1), (cellCount L z i j:ℝ)) ≤ rotatedCount L i z

theorem GapEnvironment.chain {m b : Path} {L : ℝ} {P n : ℕ} {R : ℕ → Measure GapSample}
    (h : GapEnvironment m b L P n R) (hm : ∀ i, 2 ≤ m i) (hL : 30 ≤ L) :
    ∀ᵐ z ∂gapExperiment m R, gapChain L z := by
  apply ae_all_iff.mpr
  intro i
  have hp : Monotone (cellStart L i.1) := by
    intro a b hab
    unfold cellStart
    gcongr
  have he := gaussianIntervalZeroCount_eq_sum_chain_ae _ hp 0 (gapCells L i.1)
  filter_upwards [(h.refLaw hm i).quasiMeasurePreserving.ae he] with z hz
  change _ ≤ (gaussianIntervalZeroCount _ _ (gapRef i z):ℝ)
  unfold cellCount
  rw [←Nat.cast_sum,Nat.cast_le]
  simp only [cellStart,zero_add,Nat.cast_zero,add_zero,Nat.cast_add,Nat.cast_one,←add_assoc] at hz
  unfold cellStart
  rw [←hz]
  apply gaussianIntervalZeroCount_mono le_rfl
  rw [gap_length]
  have hl : 0 < L := by linarith
  have hw := width_pos i.1
  have hh : (gapCells L i.1:ℝ) ≤ 2*L*width i.1 := Nat.floor_le (by positivity)
  linarith

open scoped Classical in
def badWindows (L T : ℝ) (Q : ℕ) (z : GapWorld) (i : GapLabels) :=
  Finset.univ.filter (fun j : Fin (gapCells L i.1) =>
    gapRef i z ∈ jetTest (cellStart L i.1 j) (gapMesh Q T) (fineError Q T))

theorem badWindows_cost {L η : ℝ} {Q n : ℕ} {z : GapWorld}
    (h : GapRegular L η Q n z) :
    (∑ i ∈ gapLabels L n, ((badWindows L (Real.log n) Q z i).card:ℝ)) * Real.log (Real.log n)
      ≤ η * Real.log n := by
  have hs := h.2
  rw [gapTotal,Finset.sum_apply] at hs
  exact hs

theorem gap_cell_sum {L : ℝ} {z : GapWorld} (hz : gapChain L z) (n : ℕ)
    (J : GapLabels → Finset ℕ) (hJ : ∀ i ∈ gapLabels L n, J i ⊆ Finset.range (gapCells L i.1)) :
    (∑ i ∈ gapLabels L n, ∑ j ∈ J i, (cellCount L z i j:ℝ)) ≤ gapTotal L n (rotatedCount L) z := by
  rw [gapTotal,Finset.sum_apply]
  exact Finset.sum_le_sum fun i hi => (Finset.sum_le_sum_of_subset_of_nonneg (hJ i hi)
    (fun _ _ _ => Nat.cast_nonneg _)).trans (hz i)

end KacChapterSeven
