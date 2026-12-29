import KacChapterSeven.GapSplice

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def available (m : Path) (L H : ℝ) (n : ℕ) (p : ℕ × ℕ) :=
  (¬∃ k, centralSegment L H n k p.2) ∨ Real.log ((p.2:ℝ)+1) < Real.log (m p.1)

theorem segment_cut {m b : Path} {L H : ℝ} {n k j : ℕ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hh : 0 < H) (hk : centralSegment L H n k j) :
    localCut m j = firstLayer (k+1) := by
  have ha : m (firstLayer k + (k+1)) ≤ (j:ℝ)+1 := by
    rw [gap_scale hp]
    exact (Real.le_log_iff_exp_le (by positivity)).mp (by linarith only [hk.2.1,hh])
  have hb : (j:ℝ)+1 < m (firstLayer (k+1)) := by
    rw [cluster_time_eq hp]
    exact (Real.log_lt_iff_lt_exp (by positivity)).mp
      (by linarith only [hk.2.2.trans (min_le_left _ _),hh])
  have h₁ := (lt_layerCut hp hL).mpr ha
  have h₂ := not_lt.mpr (le_of_not_gt fun h => hb.not_ge ((lt_layerCut hp hL).mp h))
  change layerCut m ((j:ℝ)+1) = _
  rw [firstLayer] at h₂ ⊢
  omega

theorem splice_available {m b : Path} {L H : ℝ} {n : ℕ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hh : 0 < H) (z : GapWorld) {p : ℕ × ℕ} (hs : available m L H n p) :
    tableEntry p (gapSplice L H n z) = tableEntry p z.2 := by
  by_cases he : ∃ k, centralSegment L H n k p.2
  · obtain ⟨k,hk⟩ := he
    have h : ¬p.1 < firstLayer (k+1) := by
      rw [←segment_cut hp hL hh hk,localCut,lt_layerCut hp hL]
      exact not_le_of_gt (lt_of_not_ge fun ht => (hs.resolve_left (not_not.mpr ⟨k,hk⟩)).not_ge
        (Real.log_le_log (by linarith [all_scales hp (by linarith) p.1]) ht))
    simp only [tableEntry,splice_on hL hh hk,splitEntry,if_neg h]
  · simp only [tableEntry,splice_off he]

theorem splice_prefix {b : Path} {L H : ℝ} {n k j : ℕ}
    (hL : 30 ≤ L) (hh : 0 < H) (hk : centralSegment L H n k j) (z : GapWorld) :
    clusterPrefix b (k+1) (gapSplice L H n z j) = clusterPrefix b (k+1) ((z.1 k).2 j) := by
  rw [splice_on hL hh hk]
  unfold clusterPrefix
  congr 1
  exact Finset.sum_congr rfl (fun i hi => by
    simp only [Z,splitEntry,if_pos (Finset.mem_range.mp hi)])

end KacChapterSeven
