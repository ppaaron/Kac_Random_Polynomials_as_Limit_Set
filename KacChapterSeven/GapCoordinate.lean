import KacChapterSeven.GapComparison
import KacFiniteMomentLimitSet.SparseLogCoordinate

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def logPoint (t : ℝ) := Real.exp (-Real.exp (-t))

theorem logPoint_tanh {t : ℝ} (ht : 2 ≤ t) :
    ∃ u ∈ Icc (t/2) (t/2+2), Real.tanh u = logPoint t := by
  have hl := (sparseLogCoordinate_scale_bounds (show 1 ≤ t/2 by linarith)).1
  have hu := (sparseLogCoordinate_scale_bounds (show 1 ≤ t/2+2 by linarith)).2.1
  rw [show -2*(t/2) = -t by ring] at hl
  have hh : sparseLogCoordinate (t/2+2) ≤ Real.exp (-t) := by
    refine hu.trans ((mul_le_mul_of_nonneg_right (show 4 ≤ Real.exp 4 by
      linarith [Real.add_one_le_exp 4]) (Real.exp_pos _).le).trans_eq ?_)
    rw [←Real.exp_add]
    congr 1
    ring
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' (by linarith : t/2 ≤ t/2+2)
    (sparseLogCoordinate_continuousOn (by linarith : 0 < t/2)) ⟨hh,hl⟩
  refine ⟨u,hu,?_⟩
  rw [logPoint,←he,sparseLogCoordinate,neg_neg,Real.exp_log
    (tanh_positive_of_positive (by linarith [hu.1]))]

theorem gapZone_contains {L t : ℝ} {n k : ℕ} (hL : 30 ≤ L)
    (hl : gapStart L k + gapTrim n + 10 ≤ t)
    (hr : t + gapTrim n + 10 ≤ clipRight L n k) : logPoint t ∈ gapZone L n := by
  have hh : 0 ≤ gapTrim n := by unfold gapTrim; positivity
  have ha := gap_start_large hL k
  have ht : 2 ≤ t := by linarith
  obtain ⟨u,hu,he⟩ := logPoint_tanh ht
  have hu' : 0 ≤ u := by linarith [hu.1]
  obtain ⟨hv,hv'⟩ := gapClock_bounds hu'
  let j := ⌊gapClock u - gapStart L k/2⌋₊
  let a := cellStart L k j
  have h₁ : a ≤ gapClock u := by
    have h : (j:ℝ) ≤ gapClock u - gapStart L k/2 := Nat.floor_le (by linarith [hu.1])
    unfold a cellStart
    linarith
  have h₂ : gapClock u < a+1 := by
    have h : gapClock u-gapStart L k/2 < j+1 := Nat.lt_floor_add_one _
    unfold a cellStart
    linarith
  have h₀ : 0 ≤ a := by
    unfold a cellStart
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hk := gapHorizon_covers (k:=k) hL (n:=n) (by
    have hr' := hr.trans (min_le_right _ _)
    unfold gapStart at hl
    linarith [width_pos k])
  have hj : j < gapCells L k := by
    have hr' := hr.trans (min_le_left _ _)
    rw [gap_length] at hr'
    apply Nat.le_floor
    rw [Nat.cast_succ]
    unfold a cellStart at h₁
    linarith [hu.2]
  have hwin := (clockWindow_iff h₀ hu').mpr ⟨h₁,h₂.le⟩
  refine mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr hk,mem_iUnion₂.mpr
    ⟨j,Finset.mem_range.mpr hj,?_,?_⟩⟩
  · intro v hw
    obtain ⟨h₃,h₄⟩ := (clockWindow_bounds h₀).2 hw
    constructor <;> linarith [hu.1,hu.2]
  rw [←he]
  exact ⟨real_tanh_strictMono.monotone hwin.1,real_tanh_strictMono.monotone hwin.2⟩

end KacChapterSeven
