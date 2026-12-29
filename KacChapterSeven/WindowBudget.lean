import KacChapterSeven.WindowExceptions

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open scoped Classical in
def activeMass (m : Path) (L H : ℝ) (n : ℕ) (w : MarkTable) (k : ℕ) : ℝ :=
  if liveGap L H n k then (totalOutliers L H 5 m n w k).card else 0

theorem window_minimum {a M E B : ℝ} (ha : 1 ≤ a) (hm : 0 ≤ M) (hb : 0 ≤ B)
    (h1 : E ≤ a^13) (h2 : E ≤ 6000*M^3*a + B) :
    E ≤ 6000*M*a^9 + B := by
  have ha' : 0 < a := by linarith
  rcases le_total M (a^4) with hl|hl
  · refine h2.trans ?_
    have h : M^2 ≤ (a^4)^2 := pow_le_pow_left₀ hm hl _
    linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hm ha'.le)]
  have h : a^13 ≤ M*a^9 := by
    rw [show a^13 = a^4*a^9 by ring]
    gcongr
  linarith only [h,h1,hb,show 0 ≤ a^13 by positivity]

theorem GapApprox.window_budget {L H η A : ℝ} {m b : Path} {Q n : ℕ} {z : GapWorld}
    (h : GapApprox m b L H η Q n z) (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hH : 0 ≤ H) (hn : 0 < n) (ht : 16 ≤ Real.log n)
    (hv : validMarks (byLayer (gapSplice L H n z))) {i : GapLabels} (hi : i ∈ gapLabels L n)
    (hA : 1 ≤ A) (hc : (gapCells L i.1:ℝ) ≤ A^13)
    (hr : 1+transitionLevel Q (Real.log n) ≤ A) :
    ((exceptionalWindows m b L H n z i).card:ℝ) ≤
      6000 * activeMass m L H n (gapSplice L H n z) i.1 * A^9 +
      (badWindows L (Real.log n) Q z i).card := by
  classical
  have hl : 0 ≤ activeMass m L H n (gapSplice L H n z) i.1 := by
    unfold activeMass
    split <;> positivity
  apply window_minimum hA hl (Nat.cast_nonneg _)
  · have he : (exceptionalWindows m b L H n z i).card ≤ (Finset.range (gapCells L i.1)).card :=
      Finset.card_filter_le _ _
    rw [Finset.card_range] at he
    exact (Nat.cast_le.mpr he).trans hc
  by_cases hh : liveGap L H n i.1
  · obtain ⟨J,hJ,he⟩ := h.window_cover hp hL hH hn ht hv hi hh
    rw [activeMass,if_pos hh]
    have hb := (Finset.card_le_card he).trans (Finset.card_union_le _ _)
    have hu := hb.trans (Nat.add_le_add_left Finset.card_image_le _)
    have hk := Nat.cast_le (α:=ℝ) |>.mpr hu
    rw [Nat.cast_add] at hk
    refine hk.trans (add_le_add_left (hJ.trans ?_) _)
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  have hs : exceptionalWindows m b L H n z i = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun j hj => hh (InsideGap.live hL (Finset.mem_filter.mp hj).2.1)
  rw [hs,Finset.card_empty,Nat.cast_zero]
  have ha : 0 < A := by linarith
  positivity

end KacChapterSeven
