import KacChapterSeven.EarlyPrefixTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem rightCut_le {L H : ℝ} {n : ℕ} (hn : 0 < n) (hh : 0 ≤ H) (k : ℕ) :
    rightCut L H n k ≤ n := by
  have hx : clipRight L n k-H/2 ≤ Real.log n := (sub_le_self _ (by positivity)).trans (min_le_right _ _)
  exact Nat.cast_le (α:=ℝ) |>.mp ((Nat.floor_le (Real.exp_pos _).le).trans
    ((Real.exp_le_exp.mpr hx).trans_eq (Real.exp_log (by positivity))))

theorem cut_segment {L H : ℝ} {n k j : ℕ} (hl : liveGap L H n k)
    (ha : leftCut L H k ≤ j) (hb : j < rightCut L H n k) : centralSegment L H n k j := by
  refine ⟨hl,(Real.le_log_iff_exp_le (by positivity)).mpr ?_,?_⟩
  · exact (Nat.lt_floor_add_one _).le.trans (by gcongr; exact ha)
  rw [←le_sub_iff_add_le, Real.log_le_iff_le_exp (by positivity)]
  exact (show (j:ℝ)+1 ≤ rightCut L H n k by exact_mod_cast hb).trans
    (Nat.floor_le (Real.exp_pos _).le)

def segmentCost (L H : ℝ) (P n k : ℕ) := 2*earlyCap L H n k + gapOffset L P n k

theorem gap_splice_prefix {m b : Path} {L H : ℝ} {P n k : ℕ} {z : GapWorld}
    (hL : 30 ≤ L) (hH : 0 < H) (hk : k < n) (hl : liveGap L H n k)
    (hc : cleanSplice m b L H P n z) (s : Bool) {t : ℕ} (ht : t ≤ rightCut L H n k) :
    |∑ j ∈ Finset.range t,
      (gapSign s^j*gapVar m b k (gapSplice L H n z j) - rawGap (k,s) z j)| ≤
        segmentCost L H P n k + gapSlope P n * √((t:ℝ)+1) := by
  let u := min t (leftCut L H k)
  let V := fun j => gapSign s ^ j * gapVar m b k (gapSplice L H n z j)
  let W := fun j => gapSign s ^ j * gapVar m b k ((z.1 k).2 j)
  let G := rawGap (k,s) z
  have hn := ht.trans (rightCut_le (Nat.zero_lt_of_lt hk) hH.le k)
  have hu : u ≤ t := min_le_left _ _
  have hu' : u ≤ leftCut L H k := min_le_right _ _
  have h1 := hc.1 k hk.le u (hu.trans hn) hu' _ (gapSign_abs s)
  have h2 := hc.2.1 k hk.le u (hu.trans hn) hu' _ (gapSign_abs s)
  have h3 : SignedIntervals n (gapOffset L P n k) (gapSlope P n) (gapRows m b k (z.1 k).2)
      (z.1 k).1 := not_not.mp (hc.2.2 k hk)
  have h4 := h3 _ (gapSign_abs s) 0 t (Nat.zero_le _) hn
  simp only [kacSignedIntervalDifference,Nat.sub_zero,←Finset.range_eq_Ico,mul_sub] at h4
  have he : (∑ j ∈ Finset.range t, (V j-G j)) =
      (∑ j ∈ Finset.range u, V j) - (∑ j ∈ Finset.range u, W j) + ∑ j ∈ Finset.range t, (W j-G j) := by
    have hs : (∑ j ∈ Finset.Ico u t, V j) = ∑ j ∈ Finset.Ico u t, W j := by
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hj
      have h₃ : leftCut L H k ≤ j := (min_le_iff.mp h₁).resolve_left h₂.not_ge
      simp only [V,W,gapVar,splice_prefix hL hH (cut_segment hl h₃ (h₂.trans_le ht))]
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,
      ←Finset.sum_range_add_sum_Ico V hu,←Finset.sum_range_add_sum_Ico W hu,hs]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_sub _ _).trans (add_le_add h1 h2)) h4).trans ?_)
  rw [segmentCost]
  have hh : 0 ≤ gapSlope P n := by unfold gapSlope; have := horizon_pos n; positivity
  linarith only [mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num) :
      (t:ℝ) ≤ t+1)) hh]

end KacChapterSeven
