import KacChapterSeven.GroupCover

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def boundarySites (L : ℝ) (n : ℕ) :=
  insert 0 (insert (Real.log n) (((Finset.range (gapHorizon L n+1)).image (clusterTime L)) ∪
    ((Finset.range (gapHorizon L n)).image (gapStart L))))

def boundaryZone (L : ℝ) (n : ℕ) :=
  {x | ∃ t : ℝ, logPoint t = x ∧ ∃ a ∈ boundarySites L n, |t-a| ≤ 8*gapTrim n}

theorem boundarySites_card (L : ℝ) (n : ℕ) :
    (boundarySites L n).card ≤ 2*gapHorizon L n+3 := by
  let S := (Finset.range (gapHorizon L n+1)).image (clusterTime L)
  let U := (Finset.range (gapHorizon L n)).image (gapStart L)
  have h₁ : S.card ≤ gapHorizon L n+1 := Finset.card_image_le.trans_eq (Finset.card_range _)
  have h₂ : U.card ≤ gapHorizon L n := Finset.card_image_le.trans_eq (Finset.card_range _)
  have h₃ := Finset.card_union_le S U
  have h₄ := Finset.card_insert_le (Real.log n) (S ∪ U)
  have h₅ := Finset.card_insert_le 0 (insert (Real.log n) (S ∪ U))
  change (insert 0 (insert (Real.log n) (S ∪ U))).card ≤ _
  omega

theorem time_cover {m b : Path} {L t : ℝ} {M n : ℕ}
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hM : 0 < M)
    (ht : 10+Real.log L+4.1*(M:ℝ) ≤ gapTrim n)
    (hl : 0 ≤ t) (hr : t ≤ Real.log n) :
    logPoint t ∈ gapZone L n ∪ ordinaryZone m L M n ∪ boundaryZone L n := by
  have hh : 10 ≤ gapTrim n := by
    linarith [Real.log_nonneg (by linarith : 1 ≤ L),Nat.cast_nonneg (α:=ℝ) M]
  by_cases hb : logPoint t ∈ boundaryZone L n
  · exact Or.inr hb
  have h (a : ℝ) (ha : a ∈ boundarySites L n) : 8*gapTrim n < |t-a| :=
    lt_of_not_ge fun he => hb ⟨t,rfl,a,ha,he⟩
  have h₀ := h 0 (Finset.mem_insert_self _ _)
  rw [sub_zero,abs_of_nonneg hl] at h₀
  have hT := h (Real.log n) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  rw [abs_of_nonpos (sub_nonpos.mpr hr)] at hT
  obtain ⟨k,hk,hk'⟩ := cluster_at hL (show 4.1 ≤ t by linarith)
  have hk₀ := gapHorizon_covers hL (hk.trans hr)
  have ha (p : ℕ) (hp' : p ≤ gapHorizon L n) : 8*gapTrim n < |t-clusterTime L p| :=
    h _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨p,Finset.mem_range.mpr (Nat.lt_succ_of_le hp'),rfl⟩))))
  have hs := h (gapStart L k) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk₀,rfl⟩))))
  left
  rcases le_or_gt t (gapStart L k) with he | he
  · have hx := ha k hk₀.le
    rw [abs_of_nonneg (sub_nonneg.mpr hk)] at hx
    rw [abs_of_nonpos (sub_nonpos.mpr he)] at hs
    exact Or.inr (group_cover (k:=k) hp hL hM ht (by linarith)
      (le_min (by linarith) (by linarith)))
  have hx := ha (k+1) hk₀
  rw [abs_of_nonpos (sub_nonpos.mpr hk'.le)] at hx
  rw [abs_of_nonneg (sub_nonneg.mpr he.le)] at hs
  exact Or.inl (gapZone_contains (k:=k) hL (by linarith)
    (le_min (by linarith) (by linarith)))

end KacChapterSeven
