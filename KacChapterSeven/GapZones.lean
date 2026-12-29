import KacChapterSeven.AnnulusBudget

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def gapZone (L : ℝ) (n : ℕ) :=
  ⋃ k ∈ Finset.range (gapHorizon L n), ⋃ j ∈ Finset.range (gapCells L k),
    {x | InsideGap L (gapTrim n) n k j ∧ x ∈ windowZone (cellStart L k j)}

theorem gapZone_cover {L ρ : ℝ} (hL : 30 ≤ L) (hr : 0 < ρ) (m b : Path) :
    ∀ᶠ n : ℕ in atTop, ∀ (z : GapWorld) (s : Bool), gapZone L n ⊆
      (⋃ k ∈ Finset.range (gapHorizon L n), ⋃ j ∈ keptWindows m b L (gapTrim n) n z (k,s),
        windowZone (cellStart L k j)) ∪ ⋃ p ∈ badAnnuli m b L n z, annulusZone p := by
  classical
  filter_upwards [admissible_annuli hL hr] with n ha z s x hx
  obtain ⟨k,hk,hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨j,hj,hi,hw⟩ := mem_iUnion₂.mp hx
  by_cases hh : j ∈ exceptionalWindows m b L (gapTrim n) n z (k,s)
  · obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp (window_annuli_cover (ha k j hi).1 hw)
    exact Or.inr (mem_iUnion₂.mpr ⟨p,Finset.mem_biUnion.mpr ⟨(k,s),Finset.mem_product.mpr
      ⟨hk,Finset.mem_univ _⟩,Finset.mem_biUnion.mpr ⟨j,hh,hp⟩⟩,hx⟩)
  exact Or.inl (mem_iUnion₂.mpr ⟨k,hk,mem_iUnion₂.mpr ⟨j,Finset.mem_sdiff.mpr
    ⟨Finset.mem_filter.mpr ⟨hj,hi⟩,hh⟩,hw⟩⟩)

theorem gap_function_scale (m b : Path) (k n : ℕ) (s : Bool) (w : MarkTable) (u : ℝ) :
    gapFunction m b k n s w u =
      kacSechEval (fun j => gapSign s ^ j * byDegree b w j) n u / sd m b (k+1) := by
  unfold gapFunction signedFull kacSechEval kacEval
  rw [mul_div_assoc,Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem side_window {m : Path} (hm : ∀ k, 2 ≤ m k) (b : Path) (L : ℝ)
    (n : ℕ) (w : MarkTable) (i : GapLabels) (j : ℕ) :
    sideRoots (byDegree b w) n (gapSign i.2) (windowZone (cellStart L i.1 j)) ≤
      (gapWindowRoots m b L n w i j).ncard := by
  let x := fun j => gapSign i.2 ^ j * byDegree b w j
  let a := cellStart L i.1 j
  change (realRootCount (kacPolynomial x n) (windowZone a):ℝ) ≤ _
  by_cases hp : kacPolynomial x n = 0
  · rw [hp,realRootCount_zero,Nat.cast_zero]
    exact Nat.cast_nonneg _
  have hs : sd m b (i.1+1) ≠ 0 := (zero_lt_one.trans_le (sd_large hm b _)).ne'
  have he : gapWindowRoots m b L n w i j =
      {u | u ∈ clockWindow a ∧ kacSechEval x n u = 0} := by
    ext u
    simp only [gapWindowRoots,mem_setOf_eq,gap_function_scale,div_eq_zero_iff,hs,or_false]
    rfl
  rw [he,clockWindow,ncard_kacSechEval_interval_eq_realRootCount hp]
  exact le_rfl

end KacChapterSeven
