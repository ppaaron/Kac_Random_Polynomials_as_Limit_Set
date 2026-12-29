import KacChapterSeven.WindowPrices

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def siteFloor (r : ℕ) := 1/(r:ℝ)^1000

def visibleSites (w X : ℝ) (r : ℕ) (I : Finset ℕ) (z : MarkTable) :=
  occupied (I ×ˢ degreeWindow w (siteFloor r) X) z

def siteList (w X : ℝ) (r : ℕ) (I : Finset ℕ) (z : MarkTable) :=
  (visibleSites w X r I z).image (sitePosition w)

def siteLabel (i : ℕ) (f : ℝ → MarkIndex) (x : ℝ) := ((f x).1:ℝ)-i

structure TopSite (w : ℝ) (V : Finset MarkIndex) (f : ℝ → MarkIndex) : Prop where
  mem : ∀ x ∈ V.image (sitePosition w), f x ∈ V
  exactPos : ∀ x ∈ V.image (sitePosition w), sitePosition w (f x) = x
  high : ∀ p ∈ V, p.1 ≤ (f (sitePosition w p)).1

variable {w X : ℝ} {r i : ℕ} {I : Finset ℕ} {z : MarkTable}
  {V : Finset MarkIndex} {f : ℝ → MarkIndex}

theorem top_exists (w : ℝ) (V : Finset MarkIndex) : ∃ f, TopSite w V f := by
  have h (x) (hx : x ∈ V.image (sitePosition w)) :
      ∃ p ∈ V, sitePosition w p = x ∧ ∀ q ∈ V, sitePosition w q = x → q.1 ≤ p.1 := by
    let U := V.filter (fun p => sitePosition w p = x)
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hx
    obtain ⟨p,hp,hm⟩ := Finset.exists_max_image U Prod.fst
      ⟨q,Finset.mem_filter.mpr ⟨hq,he⟩⟩
    exact ⟨p,(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2,
      fun b hb he => hm b (Finset.mem_filter.mpr ⟨hb,he⟩)⟩
  choose! f hf hg hh using h
  exact ⟨f,hf,hg,fun p hp => hh _ (Finset.mem_image_of_mem _ hp) p hp rfl⟩

theorem visible_mem {p : MarkIndex} (hw : 0 < w) (hx : 0 ≤ X) :
    p ∈ visibleSites w X r I z ↔ p.1 ∈ I ∧ sitePosition w p ∈ Icc (siteFloor r) X ∧
      flagAt p z = 1 := by
  rw [visibleSites,occupied,Finset.mem_filter,Finset.mem_product,degreeWindow_mem hw hx,and_assoc]
  rfl

theorem visible_box (hw : 0 < w) (hx : 0 ≤ X) :
    visibleSites w X r I z ⊆ occupied (siteBox w X I) z := by
  intro p hp
  obtain ⟨hl,hp,hz⟩ := (visible_mem hw hx).mp hp
  exact Finset.mem_filter.mpr ⟨(siteBox_mem hw hx).mpr ⟨hl,hp.2⟩,hz⟩

theorem visible_mono {J : Finset ℕ} (h : I ⊆ J) :
    visibleSites w X r I z ⊆ visibleSites w X r J z :=
  Finset.filter_subset_filter _ (Finset.product_subset_product h (Finset.Subset.refl _))

theorem position_eq {p q : MarkIndex} (hw : 0 < w) (he : sitePosition w p = sitePosition w q) :
    p.2 = q.2 :=
  Nat.cast_injective (R:=ℝ) ((div_left_inj' hw.ne').mp he)

theorem TopSite.label_card (i : ℕ) (h : TopSite w (visibleSites w X r I z) f) :
    ((siteList w X r I z).image (siteLabel i f)).card ≤ I.card := by
  refine (Finset.card_le_card (t:=I.image (fun l : ℕ => (l:ℝ)-i)) ?_).trans Finset.card_image_le
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_image.mpr ⟨(f x).1,(Finset.mem_product.mp
    (Finset.mem_filter.mp (h.mem x hx)).1).1,rfl⟩

end KacChapterSeven
