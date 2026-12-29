import KacChapterSeven.GapPrefixJet

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def gapDegree (L H : ℝ) (n k : ℕ) := rightCut L H n k - 1

def gapInterior (L H : ℝ) (n k : ℕ) (u : ℝ) :=
  gapStart L k + H ≤ 2*u ∧ 2*u + H ≤ clipRight L n k

theorem gapInterior.live {L H : ℝ} {n k : ℕ} {u : ℝ} (h : gapInterior L H n k u) :
    liveGap L H n k := by
  unfold liveGap
  linarith only [h.1,h.2]

theorem gapDegree_succ {L H : ℝ} {n k : ℕ} (hL : 30 ≤ L) (hH : 0 ≤ H)
    (h : liveGap L H n k) :
    gapDegree L H n k + 1 = rightCut L H n k := by
  unfold gapDegree
  apply Nat.sub_add_cancel
  apply Nat.le_floor
  rw [Nat.cast_one,Real.one_le_exp_iff]
  unfold liveGap at h
  linarith [gapStart_pos hL k]

theorem gapInterior.depth {L H : ℝ} {n k : ℕ} {u : ℝ} (h : gapInterior L H n k u)
    (hL : 30 ≤ L) (hH : 0 ≤ H)
    (hd : 20*Real.log n + 2 ≤ Real.exp (H/2)) :
    0 ≤ u ∧ 2*u ≤ Real.log n ∧ 20 * Real.log n ≤ gapDegree L H n k * Real.exp (-(2*u)) := by
  have hu : 0 ≤ u := by linarith [gapStart_pos hL k,h.1]
  have hr : 2*u+H ≤ Real.log n := h.2.trans (min_le_right _ _)
  refine ⟨hu,by linarith,?_⟩
  have hc : Real.exp (clipRight L n k-H/2) < (gapDegree L H n k:ℝ)+2 := by
    have hv : Real.exp (clipRight L n k-H/2) < (rightCut L H n k:ℝ)+1 := Nat.lt_floor_add_one _
    rw [←gapDegree_succ hL hH h.live,Nat.cast_add,Nat.cast_one] at hv
    linarith
  have he : Real.exp (H/2) * Real.exp (2*u) ≤ Real.exp (clipRight L n k-H/2) := by
    rw [←Real.exp_add,Real.exp_le_exp]
    linarith only [h.2]
  rw [Real.exp_neg,←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_right hd (Real.exp_pos (2*u)).le,hc,he,
    Real.one_le_exp_iff.mpr (show 0 ≤ 2*u by linarith)]

end KacChapterSeven
