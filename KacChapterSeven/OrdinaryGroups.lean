import KacChapterSeven.GapCoordinate

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def topTime (L : ℝ) (k r : ℕ) := clusterTime L k + 4.1*r

def deepTop (L : ℝ) (n k r : ℕ) :=
  r ≤ k ∧ clusterTime L k + 4*gapTrim n ≤ topTime L k r ∧
    topTime L k r + 4*gapTrim n ≤ min (gapStart L k) (Real.log n)

open scoped Classical in
def clusterTops (L : ℝ) (n M k : ℕ) :=
  ((Finset.range (k/M)).filter fun j => deepTop L n k ((j+1)*M)).image
    (fun j => firstLayer k + (j+1)*M)

def groupTops (L : ℝ) (M n : ℕ) :=
  (Finset.range (gapHorizon L n)).biUnion (clusterTops L n M)

def groupBand (m : Path) (L : ℝ) (M i : ℕ) :=
  logPoint '' Icc (Real.log (m i)-Real.log L - 4.1*M) (Real.log (m i)-Real.log L)

def ordinaryZone (m : Path) (L : ℝ) (M n : ℕ) :=
  ⋃ i ∈ groupTops L M n, groupBand m L M i

theorem topTime_eq {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    {k r : ℕ} (hr : r ≤ k+1) : Real.log (m (firstLayer k+r)) = topTime L k r := by
  rw [(hp.2 k).1 _ hr,cluster_time_eq hp,←Real.exp_add,Real.log_exp]
  rfl

theorem mem_groupTops {L : ℝ} {n M i : ℕ} (hM : 0 < M) :
    i ∈ groupTops L M n ↔ ∃ k < gapHorizon L n, ∃ j : ℕ,
      deepTop L n k ((j+1)*M) ∧ i = firstLayer k + (j+1)*M := by
  classical
  constructor
  · intro hi
    obtain ⟨k,hk,hj⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨j,hj',hj''⟩ := Finset.mem_image.mp hj
    exact ⟨k,Finset.mem_range.mp hk,j,(Finset.mem_filter.mp hj').2,hj''.symm⟩
  rintro ⟨k,hk,j,hh,rfl⟩
  exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr hk,Finset.mem_image.mpr
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Nat.le_div_iff_mul_le hM).mpr hh.1),hh⟩,rfl⟩⟩

theorem groupTops_size (L : ℝ) (M n : ℕ) :
    (M:ℝ) * (groupTops L M n).card ≤ ∑ k ∈ Finset.range (gapHorizon L n), width k := by
  classical
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr Finset.card_biUnion_le)
    (Nat.cast_nonneg _))
  rw [Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have he : (clusterTops L n M k).card ≤ k/M :=
    (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans_eq (Finset.card_range _)
  have hh := (Nat.mul_le_mul_left M he).trans (Nat.mul_div_le k M)
  exact (show (M:ℝ)*(clusterTops L n M k).card ≤ k by exact_mod_cast hh).trans
    (le_add_of_nonneg_right (by norm_num))

theorem groupTops_budget {L : ℝ} (hL : 30 ≤ L) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, 2.004*(M:ℝ)*(groupTops L M n).card ≤ 2.005*rho L * Real.log n := by
  have h := (gapHorizon_sum hL).const_mul 2.004
  filter_upwards [h.eventually (ge_mem_nhds (show 2.004*rho L < 2.005*rho L by
    linarith [(rho_bounds hL).1])),eventually_gt_atTop 1] with n hn hp
  rw [←mul_div_assoc,div_le_iff₀ (Real.log_pos (show (1:ℝ)<n by exact_mod_cast hp))] at hn
  linarith only [hn,groupTops_size L M n]

end KacChapterSeven
