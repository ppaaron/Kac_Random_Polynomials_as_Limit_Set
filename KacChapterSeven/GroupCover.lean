import KacChapterSeven.OrdinaryGroups

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem group_cover {m b : Path} {L t : ℝ} {M n k : ℕ}
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hM : 0 < M)
    (ht : 10+Real.log L+4.1*(M:ℝ) ≤ gapTrim n)
    (hl : clusterTime L k + 8*gapTrim n ≤ t)
    (hr : t+8*gapTrim n ≤ min (gapStart L k) (Real.log n)) :
    logPoint t ∈ ordinaryZone m L M n := by
  have hh : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hh' : 0 ≤ gapTrim n := by unfold gapTrim; positivity
  have hk := gapHorizon_covers (n:=n) (k:=k) hL
    (by linarith only [hl,hr.trans (min_le_right _ _),hh'])
  let x := (t+Real.log L-clusterTime L k)/(4.1*M)
  have hm : 0 < 4.1*(M:ℝ) := by positivity
  have hx : 0 ≤ x := div_nonneg (by linarith) hm.le
  let j := ⌊x⌋₊
  have h₁ := (le_div_iff₀ hm).mp (show (j:ℝ) ≤ x from Nat.floor_le hx)
  have h₂ := (div_lt_iff₀ hm).mp (show x < (j:ℝ)+1 from Nat.lt_floor_add_one _)
  let r := (j+1)*M
  have hj : topTime L k r = clusterTime L k + 4.1*((j:ℝ)+1)*M := by
    unfold topTime r
    push_cast
    ring
  have h₃ : t + Real.log L ≤ topTime L k r := by linarith only [hj,h₂]
  have h₄ : topTime L k r ≤ t + Real.log L + 4.1*M := by linarith only [hj,h₁]
  have h₅ : topTime L k r + 4*gapTrim n ≤ min (gapStart L k) (Real.log n) := by
    linarith only [ht,hr,h₄,hh']
  have h₆ : r ≤ k := by
    have hv := h₅.trans (min_le_left _ _)
    unfold topTime gapStart width at hv
    exact Nat.lt_succ_iff.mp (Nat.cast_lt (α:=ℝ) |>.mp (by
      rw [Nat.cast_succ]
      linarith [Nat.cast_nonneg (α:=ℝ) M]))
  have hd : deepTop L n k r := ⟨h₆,by linarith only [hl,h₃,hh,hh'],h₅⟩
  refine mem_iUnion₂.mpr ⟨firstLayer k + r,(mem_groupTops hM).mpr
    ⟨k,hk,j,hd,rfl⟩,t,?_,rfl⟩
  rw [topTime_eq hp (h₆.trans (Nat.le_succ _))]
  constructor <;> linarith only [h₃,h₄]

theorem cluster_at {L t : ℝ} (hL : 30 ≤ L) (ht : 4.1 ≤ t) :
    ∃ k : ℕ, clusterTime L k ≤ t ∧ t < clusterTime L (k+1) := by
  have he : ∃ k : ℕ, t < clusterTime L (k+1) := by
    obtain ⟨k,hk⟩ := exists_nat_gt t
    exact ⟨k,hk.trans_le ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans
      ((le_self_pow₀ (width_ge k) (by decide : 2 ≠ 0)).trans (cluster_time_bounds hL k).1))⟩
  refine ⟨Nat.find he,?_,Nat.find_spec he⟩
  cases h : Nat.find he with
  | zero => simpa [clusterTime] using ht
  | succ k => exact le_of_not_gt (Nat.find_min he (m:=k) (by omega))

end KacChapterSeven
