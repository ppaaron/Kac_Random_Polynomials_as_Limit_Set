import KacChapterSeven.GapEnvironment

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def centralSegment (L H : ℝ) (n k j : ℕ) :=
  liveGap L H n k ∧ gapStart L k + H/2 ≤ Real.log ((j:ℝ)+1) ∧
    Real.log ((j:ℝ)+1) + H/2 ≤ clipRight L n k

theorem segment_separation {L H : ℝ} {n k i j : ℕ} (hL : 30 ≤ L) (hh : 0 < H)
    (hk : centralSegment L H n k j) (hi : centralSegment L H n i j) : k = i := by
  have hs : StrictMono (clusterTime L) := by
    apply strictMono_nat_of_lt_succ
    intro k
    rw [cluster_time_next]
    exact lt_add_of_pos_right _ (mul_pos (by linarith) (width_pos k))
  have ha (p q : ℕ) (hp : centralSegment L H n p j)
      (hq : centralSegment L H n q j) (hl : p < q) : False := by
    have hu := hp.2.2.trans ((min_le_left _ _).trans (hs.monotone hl))
    have hv := hq.2.1
    unfold gapStart at hv
    linarith only [hu,hv,hh,width_pos q]
  exact le_antisymm (le_of_not_gt (ha i k hi hk)) (le_of_not_gt (ha k i hk hi))

theorem segment_before {L H : ℝ} {n k j : ℕ} (hh : 0 < H)
    (hk : centralSegment L H n k j) : j < n := by
  have h := hk.2.2.trans (min_le_right _ _)
  by_contra! he
  have hn : (0:ℝ) < n := by
    by_contra! h'
    have hn' : n = 0 := by exact_mod_cast (le_antisymm h' (Nat.cast_nonneg _))
    rw [hn',Nat.cast_zero,Real.log_zero] at h
    linarith only [hh,h,Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg j))]
  linarith only [hh,h,Real.log_le_log hn (show (n:ℝ) ≤ (j:ℝ)+1 from
    (Nat.cast_le.mpr he).trans (le_add_of_nonneg_right zero_le_one))]

open scoped Classical in
def gapIndex (L H : ℝ) (n j : ℕ) :=
  if h : ∃ k, centralSegment L H n k j then h.choose else 0

theorem gapIndex_on {L H : ℝ} {n k j : ℕ} (hL : 30 ≤ L) (hh : 0 < H)
    (hk : centralSegment L H n k j) : gapIndex L H n j = k := by
  have h : ∃ k, centralSegment L H n k j := ⟨k,hk⟩
  rw [gapIndex,dif_pos h]
  exact segment_separation hL hh h.choose_spec hk

end KacChapterSeven
