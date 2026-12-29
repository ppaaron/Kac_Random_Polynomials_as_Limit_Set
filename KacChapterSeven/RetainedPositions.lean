import KacChapterSeven.RemovalCost

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open scoped Classical in
def groupRetained (S E : Finset ℝ) (l : ℝ → ℝ) (δ : ℝ) :=
  S.filter fun x => x ∈ E ∨ ∀ y ∈ S, y ∉ E → l y = l x → x ≤ y+δ

variable {S E : Finset ℝ} {l : ℝ → ℝ} {δ x y : ℝ}

theorem retained_sub (S E : Finset ℝ) (l : ℝ → ℝ) (δ : ℝ) : groupRetained S E l δ ⊆ S :=
  Finset.filter_subset _ _

theorem retain_first (hx : x ∈ S) (he : x ∉ E) (l : ℝ → ℝ) (hd : 0 ≤ δ) :
    ∃ y ∈ groupRetained S E l δ, y ∉ E ∧ l y = l x ∧ y ≤ x ∧
      ∀ z ∈ S, z ∉ E → l z = l x → y ≤ z := by
  classical
  let U := S.filter fun z => z ∉ E ∧ l z = l x
  have hu : x ∈ U := Finset.mem_filter.mpr ⟨hx,he,rfl⟩
  obtain ⟨y,hy,hh⟩ := Finset.exists_min_image U id ⟨x,hu⟩
  obtain ⟨hy',hn,hl⟩ := Finset.mem_filter.mp hy
  have hv (z : ℝ) (hz : z ∈ S) (hn : z ∉ E) (he : l z = l x) : y ≤ z :=
    hh z (Finset.mem_filter.mpr ⟨hz,hn,he⟩)
  exact ⟨y,Finset.mem_filter.mpr ⟨hy',Or.inr (fun z hz he h =>
    (hv z hz he (h.trans hl)).trans (le_add_of_nonneg_right hd))⟩,hn,hl,hh x hu,hv⟩

theorem discarded_later (hx : x ∈ S) (he : x ∉ groupRetained S E l δ) (hd : 0 ≤ δ) :
    ∃ y ∈ groupRetained S E l δ, y ∉ E ∧ l y = l x ∧ y+δ < x := by
  classical
  have h₁ := not_or.mp (show ¬(x ∈ E ∨ ∀ y ∈ S, y ∉ E → l y = l x → x ≤ y+δ) from
    fun h => he (Finset.mem_filter.mpr ⟨hx,h⟩))
  obtain ⟨y,hy,hn,hl,_,hh⟩ := retain_first hx h₁.1 l hd
  refine ⟨y,hy,hn,hl,lt_of_not_ge (fun ht => h₁.2 ?_)⟩
  intro z hz hm hv
  linarith [hh z hz hm hv]

theorem retained_near (hx : x ∈ groupRetained S E l δ) (he : x ∉ E)
    (hy : y ∈ S) (hn : y ∉ E) (hl : l y = l x) : x ≤ y+δ := by
  classical
  exact ((Finset.mem_filter.mp hx).2.resolve_left he) y hy hn hl

theorem retained_separated {A : Finset ℝ} (ha : ∀ z ∈ S, z ∈ E ∨ l z ∈ A)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ < |x-y|) :
    (groupRetained S E l δ).card ≤ E.card + A.card := by
  let R := groupRetained S E l δ
  have hr := retained_sub S E l δ
  have hh : (R \ E).card ≤ A.card := by
    apply Finset.card_le_card_of_injOn l
    · intro z hz
      obtain ⟨hz,hz'⟩ := Finset.mem_sdiff.mp hz
      exact (ha z (hr hz)).resolve_left hz'
    intro x hx y hy hl
    obtain ⟨hx,hx'⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hy,hy'⟩ := Finset.mem_sdiff.mp hy
    by_contra h
    have hu := retained_near hx hx' (hr hy) hy' hl.symm
    have hv := retained_near hy hy' (hr hx) hx' hl
    exact (hs x (hr hx) y (hr hy) h).not_ge (abs_le.mpr (by constructor <;> linarith))
  have hu : R ⊆ E ∪ (R \ E) := by
    intro i hi
    by_cases hz : i ∈ E
    · exact Finset.mem_union_left _ hz
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi,hz⟩)
  exact ((Finset.card_le_card hu).trans (Finset.card_union_le _ _)).trans (Nat.add_le_add_left hh _)

end KacChapterSeven
