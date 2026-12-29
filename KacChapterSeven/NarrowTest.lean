import KacChapterSeven.NarrowBounds

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

variable {M n k r i d e s : ℕ} {L X σ δ H : ℝ} {m b : Path} {z : MarkTable}
  {D : Finset MarkIndex} {f : ℝ → MarkIndex} {I : Finset ℕ}

theorem position_nn {w : ℝ} (hw : 0 < w) (p : MarkIndex) : 0 ≤ sitePosition w p :=
  div_nonneg (Nat.cast_nonneg _) hw.le

theorem visible_control (hw : 0 < m i) (hx : 0 ≤ X) (hs : layerSlice i d e ⊆ I)
    (he : z ∉ jointFailure (m i) X (4*(1+X)) H H I) :
    SeparatedCost (siteList (m i) X r (layerSlice i d e) z) (4*(1+X)) H ∧
    ((siteList (m i) X r (layerSlice i d e) z).card:ℝ) < H := by
  have hu := (visible_mono (X:=X) (w:=m i) (r:=r) (z:=z) hs).trans (visible_box hw hx)
  exact ⟨separated_of_spacing hw (fun h => he (Or.inl h)) (Finset.image_mono _ hu),
    lt_of_le_of_lt (Nat.cast_le.mpr (Finset.card_image_le.trans (Finset.card_le_card hu)))
      (lt_of_not_ge (fun h => he (Or.inr h)))⟩

theorem TopSite.narrow (g : GroupScale L n i k r) (hp : InwardParameters L m b)
    (hr : WindowSize M r) (hl : ratePower r 10100 ≤ L)
    (hx : 1 ≤ X) (hu : X ≤ ratePower r 4) (hd : d ≤ nearbyDepth r) (he : e ≤ nearbyDepth r)
    (hz : validMarks (byLayer z)) (hσ : |σ| = 1) (hh : NarrowSpacing r L δ H)
    (h : TopSite (m i) (visibleSites (m i) X r (layerSlice i d e) z) f)
    (ht : layerSlice i d e ⊆ I) (hb : z ∉ jointFailure (m i) X (4*(1+X)) H H I)
    (hn : 2*D.card < refCount m M i d z) (hs : s ≤ r) :
    MarkTest D (sitePosition (m i)) (siteList (m i) X r (layerSlice i d e) z)
      (siteAmp (m i) (visibleSites (m i) X r (layerSlice i d e) z) f b σ z)
      (siteLabel i f) L X H δ (-(d:ℝ)) (groupLength M) s := by
  have hw : 0 < m i := by linarith [all_scales hp (by linarith [g.large]) i]
  have hx' := zero_le_one.trans hx
  have hv := visible_control (r:=r) hw hx' ht hb
  have hH := (rate_one r (by norm_num : (0:ℝ) ≤ 10001)).trans hh.lower
  refine ⟨by linarith only [hh.upper,hH],hh.positive,hh.small,hv.1.spacing hx'
    (zero_le_one.trans hH) ?_,hh.upper,?_,?_,hh.cost hr.toRateScale hx' hu hs,
    fun p _ => position_nn hw p,h.references hw hx hr.reference hn⟩
  · intro x hs
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
    exact ⟨position_nn hw _,((visible_mem hw hx').mp hp).2.1.2⟩
  · have hi (p) (h' : p ∈ visibleSites (m i) X r (layerSlice i d e) z) :
        p.1 ∈ nearLayers i r := slice_sub hd he ((visible_mem hw hx').mp h').1
    intro x hx
    refine h.amplitude hw hp g.large hz hσ (fun p hm => g.near (hi p hm)) hx ?_
    exact (Nat.cast_le.mpr (group_card hw hi x)).trans
      ((hr.layer_card (le_refl (nearbyDepth r)) i).trans
        ((rate_mono _ (by norm_num)).trans hl))
  exact hv.2.le.trans (hh.upper.trans (by linarith only [Real.add_one_le_exp (L*δ/100)]))

end KacChapterSeven
