import KacChapterSeven.InteriorCover
import KacLimitSet2611.KacOriginBandRootCover

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def groupLevel (n : ℕ) := ⌈4*Real.log n⌉₊

def groupCount (m : Path) (L : ℝ) (M n i : ℕ) (x : Path) :=
  max (sideRoots x n 1 (groupBand m L M i)) (sideRoots x n (-1) (groupBand m L M i))

def groupCap (m : Path) (L : ℝ) (M n i : ℕ) (x : Path) :=
  min (groupCount m L M n i x) (groupLevel n : ℝ)

def cappedGroups (m : Path) (L : ℝ) (M n : ℕ) (x : Path) :=
  ∑ i ∈ groupTops L M n, 2 * groupCap m L M n i x

theorem groupCount_nonneg (m : Path) (L : ℝ) (M n i : ℕ) (x : Path) :
    0 ≤ groupCount m L M n i x :=
  le_max_of_le_left (Nat.cast_nonneg _)

theorem groupCap_nonneg (m : Path) (L : ℝ) (M n i : ℕ) (x : Path) :
    0 ≤ groupCap m L M n i x :=
  le_min (groupCount_nonneg _ _ _ _ _ _) (Nat.cast_nonneg _)

theorem ordinary_counts (m : Path) (L : ℝ) (M n : ℕ) (x : Path) :
    sideRoots x n 1 (ordinaryZone m L M n) + sideRoots x n (-1) (ordinaryZone m L M n)
      ≤ ∑ i ∈ groupTops L M n, 2 * groupCount m L M n i x := by
  have hs (σ : ℝ) : sideRoots x n σ (ordinaryZone m L M n) ≤
      ∑ i ∈ groupTops L M n, sideRoots x n σ (groupBand m L M i) := by
    unfold sideRoots
    rw [←Nat.cast_sum]
    exact Nat.cast_le.mpr (realRootCount_union_finset_le_sum _ _ _)
  refine (add_le_add (hs 1) (hs (-1))).trans ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)

theorem cappedGroups_upper (m : Path) (L : ℝ) (M n : ℕ) (x : Path) {U : ℝ} (hu : 0 ≤ U)
    (h : (realRootCount (kacPolynomial x n) (Icc (-1) 1):ℝ) ≤ U +
      (sideRoots x n 1 (ordinaryZone m L M n) + sideRoots x n (-1) (ordinaryZone m L M n))) :
    inwardCap x n ≤ U + cappedGroups m L M n x := by
  by_cases ht : ∀ i ∈ groupTops L M n, groupCount m L M n i x ≤ groupLevel n
  · have he : cappedGroups m L M n x =
        ∑ i ∈ groupTops L M n, 2*groupCount m L M n i x :=
      Finset.sum_congr rfl (fun i hi => by rw [groupCap,min_eq_left (ht i hi)])
    rw [he]
    exact (min_le_right _ _).trans (h.trans (add_le_add_right (ordinary_counts m L M n x) _))
  push Not at ht
  obtain ⟨i,hi,hi'⟩ := ht
  have hv : 2*groupCap m L M n i x ≤ cappedGroups m L M n x :=
    Finset.single_le_sum (f:=fun i => 2*groupCap m L M n i x)
      (fun i _ => mul_nonneg (by norm_num) (groupCap_nonneg _ _ _ _ _ _)) hi
  rw [groupCap,min_eq_right hi'.le,groupLevel] at hv
  exact (min_le_left _ _).trans (by
    linarith only [hu,hv,Nat.le_ceil (4*Real.log n),Real.log_natCast_nonneg n])

theorem inner_split (x : Path) (n : ℕ) :
    (realRootCount (kacPolynomial x n) (Icc (-1) 1):ℝ) ≤
    sideRoots x n 1 (Icc 0 1) + sideRoots x n (-1) (Icc 0 1) := by
  have he : Icc (-1:ℝ) 0 = (fun t => -t) '' Icc (0:ℝ) 1 := by
    ext u
    simp only [mem_Icc,mem_image]
    exact ⟨fun ⟨ha,hb⟩ => ⟨-u,⟨by linarith,by linarith⟩,neg_neg _⟩,
      by rintro ⟨t,⟨ht,ht'⟩,rfl⟩; constructor <;> linarith⟩
  have h := realRootCount_Icc_split_le (kacPolynomial x n) (-1) 0 1
  rw [he,realRootCount_negImage_eq_alternating,add_comm] at h
  unfold sideRoots
  simp only [one_pow,one_mul,←Nat.cast_add,Nat.cast_le]
  exact h

end KacChapterSeven
