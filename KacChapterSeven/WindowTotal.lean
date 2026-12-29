import KacChapterSeven.WindowBudget

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem activeMass_sum {m : Path} {L H : ℝ} {n : ℕ} {w : MarkTable}
    (hL : 30 ≤ L) (hh : 0 ≤ H) (hv : validMarks (byLayer w))
    (ha : w ∉ advanceFailure m n 5) :
    (∑ i ∈ gapLabels L n, activeMass m L H n w i.1) * H ≤ 184*Real.log n := by
  classical
  let S := (Finset.range (gapHorizon L n)).filter (liveGap L H n)
  have hg : ∀ k ∈ S, liveGap L H n k := fun _ hk => (Finset.mem_filter.mp hk).2
  have he := gapOutliers_bound hL hh hv ha (markRectangle (tableLimit 5 n) n) S hg
  unfold S at he
  rw [Finset.sum_filter] at he
  rw [gapLabels,Finset.sum_product]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,two_smul,Finset.sum_add_distrib]
  unfold activeMass totalOutliers
  unfold advanceBound at he
  linarith only [he]

def windowMass (m b : Path) (L H : ℝ) (n : ℕ) (z : GapWorld) :=
  ∑ i ∈ gapLabels L n, ((exceptionalWindows m b L H n z i).card:ℝ)

theorem GapApprox.window_total {L η A : ℝ} {m b : Path} {Q n : ℕ} {z : GapWorld}
    (h : GapApprox m b L (A^10) η Q n z) (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hn : 0 < n) (ht : 16 ≤ Real.log n)
    (hv : validMarks (byLayer (gapSplice L (A^10) n z)))
    (hA : 1 ≤ A) (hc : ∀ k < gapHorizon L n, (gapCells L k:ℝ) ≤ A^13)
    (hr : 1+transitionLevel Q (Real.log n) ≤ A)
    (hd : 1104000*Real.log (Real.log n) ≤ η*A) :
    windowMass m b L (A^10) n z * Real.log (Real.log n) ≤ 2*η*Real.log n := by
  have ha : 0 < A := by linarith
  have ht' := Real.log_natCast_nonneg n
  have h0 : 0 ≤ Real.log (Real.log n) := Real.log_nonneg (by linarith)
  have hs := Finset.sum_le_sum (s:=gapLabels L n) (fun i hi =>
    h.window_budget hp hL (by positivity) hn ht hv hi hA
      (hc _ (Finset.mem_range.mp (Finset.mem_product.mp hi).1)) hr)
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum] at hs
  unfold windowMass
  refine (mul_le_mul_of_nonneg_right hs h0).trans ?_
  rw [add_mul]
  have hb := badWindows_cost h.1
  rw [show 2*η*Real.log n = η*Real.log n+η*Real.log n by ring]
  refine add_le_add ?_ hb
  have hu := activeMass_sum hL (by positivity : 0 ≤ A^10) hv h.2.1
  apply le_of_mul_le_mul_right _ ha
  linarith only [mul_le_mul_of_nonneg_right hu h0,mul_le_mul_of_nonneg_right hd ht']

end KacChapterSeven
