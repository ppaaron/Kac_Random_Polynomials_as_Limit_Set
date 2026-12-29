import KacChapterSeven.VisibleSites

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def positionGroup (w : ℝ) (V : Finset MarkIndex) (x : ℝ) :=
  V.filter (fun p => sitePosition w p = x)

def signedTerm (b : Path) (σ : ℝ) (z : MarkTable) (p : MarkIndex) :=
  σ^p.2*b p.1*amplitudeAt p z

def siteAmp (w : ℝ) (V : Finset MarkIndex) (f : ℝ → MarkIndex)
    (b : Path) (σ : ℝ) (z : MarkTable) (x : ℝ) :=
  (∑ p ∈ positionGroup w V x, signedTerm b σ z p)/|b (f x).1|

variable {w x σ L : ℝ} {V : Finset MarkIndex} {f : ℝ → MarkIndex} {z : MarkTable}
  {p q : MarkIndex} {m b : Path} {i k : ℕ}

theorem site_term (b : Path) (hz : validMarks (byLayer z)) (hs : |σ| = 1)
    (p : MarkIndex) : |b p.1| ≤ |signedTerm b σ z p| ∧ |signedTerm b σ z p| ≤ 2*|b p.1| := by
  have hh : amplitudeAt p z ∈ Icc (1:ℝ) 2 := (hz p.1 p.2).2
  rw [signedTerm,abs_mul,abs_mul,abs_pow,hs,one_pow,one_mul,abs_of_pos (by linarith [hh.1] :
    0 < amplitudeAt p z)]
  exact ⟨le_mul_of_one_le_right (abs_nonneg _) hh.1,
    by rw [mul_comm]; gcongr; exact hh.2⟩

theorem group_identical (hw : 0 < w) (hp : p ∈ positionGroup w V x)
    (hq : q ∈ positionGroup w V x) (he : p.1 = q.1) : p = q :=
  Prod.ext he (position_eq hw (((Finset.mem_filter.mp hp).2).trans
    ((Finset.mem_filter.mp hq).2).symm))

theorem TopSite.fiber (h : TopSite w V f) (hx : x ∈ V.image (sitePosition w)) :
    f x ∈ positionGroup w V x := Finset.mem_filter.mpr ⟨h.mem _ hx,h.exactPos _ hx⟩

theorem TopSite.lower (h : TopSite w V f) (hw : 0 < w)
    (hx : x ∈ V.image (sitePosition w)) (hp : p ∈ (positionGroup w V x).erase (f x)) :
    p.1 < (f x).1 := by
  obtain ⟨he,hp⟩ := Finset.mem_erase.mp hp
  have hb := h.high p (Finset.mem_filter.mp hp).1
  rw [(Finset.mem_filter.mp hp).2] at hb
  exact lt_of_le_of_ne hb (fun h' => he (group_identical hw hp (h.fiber hx) h'))

theorem group_card (hw : 0 < w) {I : Finset ℕ} (h : ∀ p ∈ V, p.1 ∈ I) (x : ℝ) :
    (positionGroup w V x).card ≤ I.card := by
  rw [←Finset.card_image_of_injOn (f:=Prod.fst) (s:=positionGroup w V x)
    (fun _ hp _ hq he => group_identical hw hp hq he)]
  exact Finset.card_le_card (Finset.image_subset_iff.mpr
    (fun p hp => h p (Finset.mem_filter.mp hp).1))

theorem ordinaryIndex.nonzero (hi : ordinaryIndex k i) (hp : InwardParameters L m b)
    (hL : 30 ≤ L) : 0 < |b i| := by
  have hm := all_scales hp (by linarith)
  have ha : 0 < sd m b k := prefixSD_pos hm b _
  have hb : 0 < m (firstLayer k) := by linarith [hm (firstLayer k)]
  rw [hi.amplitude hp hL]
  positivity

end KacChapterSeven
