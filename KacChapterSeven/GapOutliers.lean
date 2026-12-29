import KacChapterSeven.GapSpacing

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

open scoped Classical in
def advancingPairs (m : Path) (n : ℕ) (w : MarkTable) (s : Finset (ℕ × ℕ)) :=
  s.filter fun p => p.2 ≤ n ∧ flagAt p w = 1 ∧ 0 ≤ leadDistance m p.1 p.2

open scoped Classical in
def gapOutliers (L H : ℝ) (m : Path) (n : ℕ) (w : MarkTable)
    (s : Finset (ℕ × ℕ)) (k : ℕ) :=
  (advancingPairs m n w s).filter fun p => affectsGap L H n m p k

theorem mem_gapOutliers {L H : ℝ} {m : Path} {n k : ℕ} {w : MarkTable}
    {s : Finset (ℕ × ℕ)} {p : ℕ × ℕ} (hH : 0 ≤ H) :
    p ∈ gapOutliers L H m n w s k ↔ p ∈ s ∧ p.2 ≤ n ∧ flagAt p w = 1 ∧
      affectsGap L H n m p k := by
  simp only [gapOutliers,advancingPairs,Finset.mem_filter]
  exact ⟨fun ⟨⟨hp,hj,hf,_⟩,hd⟩ => ⟨hp,hj,hf,hd⟩,
    fun ⟨hp,hj,hf,hd⟩ => ⟨⟨hp,hj,hf,(div_nonneg hH (by norm_num : (0:ℝ) ≤ 2)).trans (affect_distance hd)⟩,hd⟩⟩

theorem gapOutliers_bound {L H A : ℝ} {m : Path} {n : ℕ} {w : MarkTable}
    (hL : 30 ≤ L) (hH : 0 ≤ H) (hv : validMarks (byLayer w))
    (ha : w ∉ advanceFailure m n A) (s : Finset (ℕ × ℕ)) (g : Finset ℕ)
    (hg : ∀ k ∈ g, liveGap L H n k) :
    (∑ k ∈ g, ((gapOutliers L H m n w s k).card:ℝ)) * (H/2) <
      advanceBound A * Real.log n := by
  classical
  let r := advancingPairs m n w s
  have hr : ∀ p ∈ r, p.2 ≤ n ∧ flagAt p w = 1 ∧ 0 ≤ leadDistance m p.1 p.2 :=
    fun _ hp => (Finset.mem_filter.mp hp).2
  apply lt_of_le_of_lt _ (advance_subset hv ha r hr)
  have h (k : ℕ) : ((gapOutliers L H m n w s k).card:ℝ) =
      ∑ p ∈ r, if affectsGap L H n m p k then (1:ℝ) else 0 := by
    rw [Finset.sum_boole]
    rfl
  simp_rw [h]
  rw [Finset.sum_comm,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  rw [Finset.sum_boole]
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  apply affect_count hL hH (hr _ hp).2.2
  exact fun i hi => ⟨hg i (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩

end KacChapterSeven
