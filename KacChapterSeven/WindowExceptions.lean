import KacChapterSeven.ResidualStability

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def gapWindowRoots (m b : Path) (L : ℝ) (n : ℕ) (w : MarkTable) (i : GapLabels) (j : ℕ) :=
  {u | u ∈ clockWindow (cellStart L i.1 j) ∧ gapFunction m b i.1 n i.2 w u = 0}

open scoped Classical in
def exceptionalWindows (m b : Path) (L H : ℝ) (n : ℕ) (z : GapWorld) (i : GapLabels) :=
  (Finset.range (gapCells L i.1)).filter fun j =>
    InsideGap L H n i.1 j ∧
    cellCount L z i j < (gapWindowRoots m b L n (gapSplice L H n z) i j).ncard

theorem gap_start_large {L : ℝ} (hL : 30 ≤ L) (k : ℕ) : 1 ≤ gapStart L k/2 := by
  have hl : 0 ≤ L := by linarith
  unfold gapStart clusterTime
  have h : 0 ≤ (4.1+4*L)/2 * k * ((k:ℝ)+1) := by positivity
  linarith [width_pos k]

theorem InsideGap.live {L H : ℝ} {n k j : ℕ} (hL : 30 ≤ L) (h : InsideGap L H n k j) :
    liveGap L H n k := by
  have ha : 0 ≤ cellStart L k j := by unfold cellStart; linarith [gap_start_large hL k, Nat.cast_nonneg (α:=ℝ) j]
  have hu := (clockWindow_bounds ha).1
  exact (h _ (left_mem_Icc.mpr (by linarith))).live

theorem GapApprox.window_cover {L H η : ℝ} {m b : Path} {Q n : ℕ} {z : GapWorld}
    (h : GapApprox m b L H η Q n z) (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hH : 0 ≤ H) (hn : 0 < n) (ht : 16 ≤ Real.log n)
    (hv : validMarks (byLayer (gapSplice L H n z))) {i : GapLabels} (hi : i ∈ gapLabels L n)
    (hl : liveGap L H n i.1) :
    let M := (totalOutliers L H 5 m n (gapSplice L H n z) i.1).card
    ∃ J : Finset ℕ, (J.card:ℝ) ≤ 6000*M^3*(1+transitionLevel Q (Real.log n)) ∧
    exceptionalWindows m b L H n z i ⊆
      J ∪ (badWindows L (Real.log n) Q z i).image Fin.val := by
  classical
  have hs := residual_support hp hL hH hv h.2.1 hn hl i.2
  obtain ⟨J,hJ,hj⟩ := hs.dichotomy (gap_start_large hL i.1)
    (transitionLevel_bounds (Q:=Q) ht).1 (gapCells L i.1)
  refine ⟨J,hJ,?_⟩
  intro j hj'
  obtain ⟨hj₁,hj₂,hj₃⟩ := Finset.mem_filter.mp hj'
  have hj₀ := Finset.mem_range.mp hj₁
  have ha : 1 ≤ cellStart L i.1 j :=
    (gap_start_large hL i.1).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  by_cases hm : j ∈ J
  · exact Finset.mem_union_left _ hm
  apply Finset.mem_union_right
  by_contra he
  have hx : gapRef i z ∉ jetTest (cellStart L i.1 j) (gapMesh Q (Real.log n))
      (fineError Q (Real.log n)) :=
    fun h' => he (Finset.mem_image.mpr ⟨⟨j,hj₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩,rfl⟩)
  have hd : gapRef i z ∉ gapNormBad (cellStart L i.1 j) ((Real.log n)^2) :=
    fun h' => h.1.1 (mem_iUnion₂.mpr ⟨i,hi,mem_iUnion₂.mpr ⟨j,hj₁,h'⟩⟩)
  have hk := Finset.mem_range.mp (Finset.mem_product.mp hi).1
  exact hj₃.not_ge (stable_window ha ht hx hd (differentiable_kacSechEval _ _).continuous
    hs.differentiable (hj _ hj₀ hm) (h.2.2 _ hk j hj₀ hj₂ i.2))

end KacChapterSeven
