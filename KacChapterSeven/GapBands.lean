import KacChapterSeven.GapMoments

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def bandLeft (L : ℝ) (k : ℕ) := ⌈Real.exp (gapStart L k)⌉₊
def bandRight (L γ : ℝ) (k : ℕ) := ⌈Real.exp (clusterTime L (k+1) - γ*width k)⌉₊
def band (L γ : ℝ) (k : ℕ) := Finset.Ico (bandLeft L k) (bandRight L γ k)
def lowerSite (L γ : ℝ) (k : ℕ) := gapStart L k/2 + γ*width k
def upperSite (L γ : ℝ) (k : ℕ) := clusterTime L (k+1)/2 - γ*width k

theorem gapStart_pos {L : ℝ} (hL : 30 ≤ L) (k : ℕ) : 0 < gapStart L k := by
  have hl : 0 < L := by linarith
  have := width_pos k
  unfold gapStart clusterTime
  positivity

theorem site_length (L γ : ℝ) (k : ℕ) :
    upperSite L γ k = lowerSite L γ k + 2*(L-γ)*width k := by
  rw [upperSite,lowerSite,gap_length]
  ring

theorem bandLeft_size {L : ℝ} (hL : 30 ≤ L) (k : ℕ) :
    (bandLeft L k:ℝ) ≤ 2 * Real.exp (gapStart L k) := by
  unfold bandLeft
  linarith only [Nat.ceil_lt_add_one (Real.exp_pos (gapStart L k)).le,
    Real.one_le_exp (gapStart_pos hL k).le]

theorem bandRight_size {L γ : ℝ} (hL : 30 ≤ L) (hg : γ < L) (k : ℕ) :
    (bandRight L γ k:ℝ) ≤ 2 * Real.exp (clusterTime L (k+1) - γ*width k) := by
  have he : 0 ≤ clusterTime L (k+1) - γ*width k := by
    rw [gap_length]
    linarith only [gapStart_pos hL k,mul_nonneg (show 0 ≤ 4*L-γ by linarith) (width_pos k).le]
  unfold bandRight
  linarith only [Nat.ceil_lt_add_one (Real.exp_pos (clusterTime L (k+1)-γ*width k)).le,
    Real.one_le_exp he]

theorem band_order {L γ : ℝ} (hL : 30 ≤ L) (hg : γ < L) (k : ℕ) :
    bandLeft L k ≤ bandRight L γ k := by
  apply Nat.ceil_mono
  rw [Real.exp_le_exp,gap_length]
  linarith only [mul_nonneg (show 0 ≤ 4*L-γ by linarith) (width_pos k).le]

theorem band_decay (L γ : ℝ) (k : ℕ) :
    Real.exp (γ*width k) ≤ (bandRight L γ k:ℝ)*Real.exp (-2*upperSite L γ k) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.exp_pos _).le)
  rw [← Real.exp_add,upperSite]
  exact le_of_eq (by congr 1; ring)

theorem band_disjoint {L γ : ℝ} (hL : 30 ≤ L) (hg : 0 < γ) :
    Pairwise (Function.onFun Disjoint (band L γ)) := by
  have hs : StrictMono (clusterTime L) := by
    apply strictMono_nat_of_lt_succ
    intro k
    rw [cluster_time_next]
    exact lt_add_of_pos_right _ (mul_pos (by linarith) (width_pos k))
  have ht (k j : ℕ) (h : k < j) : bandRight L γ k ≤ bandLeft L j := by
    apply Nat.ceil_mono
    rw [Real.exp_le_exp,gapStart]
    exact (sub_le_self _ (mul_pos hg (width_pos k)).le).trans
      ((hs.monotone h).trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (width_pos j).le)))
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro p hi hj
  obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hi
  obtain ⟨hc,hd⟩ := Finset.mem_Ico.mp hj
  rcases lt_or_gt_of_ne hij with h|h
  · exact (hb.trans_le (ht _ _ h)).not_ge hc
  · exact (hd.trans_le (ht _ _ h)).not_ge ha

end KacChapterSeven
