import KacChapterSeven.NarrowTest

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def groupDrops (m : Path) (L : ℝ) (M n i : ℕ) (z : GapWorld) :=
  earlyPairs m M (groupCutoff L n) n i z.2

def NarrowError (m b : Path) (L : ℝ) (M n i r : ℕ) (X : ℝ) (z : GapWorld) :=
  ∀ d e, d ≤ nearbyDepth r → e ≤ nearbyDepth r → groupPad M ≤ e → d ≤ M+e →
    ∀ f, TopSite (m i) (visibleSites (m i) X r (layerSlice i d e) z.2) f →
    ∀ σ : ℝ, |σ| = 1 →
    GroupRemainder (m i) L M n (fun j => σ^j*gapPoints L n b z j) |b i|
      (groupDrops m L M n i z) (sitePosition (m i)) (siteList (m i) X r (layerSlice i d e) z.2)
      (siteAmp (m i) (visibleSites (m i) X r (layerSlice i d e) z.2) f b σ z.2)
      (siteLabel i f) (-(d:ℝ)) X r

theorem GroupRemainder.mono {ι : Type} {D : Finset ι} {p : ι → ℝ}
    {S : Finset ℝ} {c l : ℝ → ℝ} {w L A b X : ℝ} {M n s r : ℕ} {x : Path}
    (h : GroupRemainder w L M n x A D p S c l b X r) (hs : s ≤ r) :
    GroupRemainder w L M n x A D p S c l b X s :=
  fun U q hu => h U q (hu.trans hs)

variable {M n k r i : ℕ} {L X σ : ℝ} {m b : Path} {z : GapWorld}

theorem NarrowError.thin (g : GroupScale L n i k r) (hp : InwardParameters L m b)
    (hr : WindowSize M r) (hl : ratePower r 10100 ≤ L)
    (hx : 1 ≤ X) (hu : X ≤ ratePower r 4)
    (hz : GroupSample m b L n z) (hσ : |σ| = 1)
    (hd : 10*allowanceD m L M n i z ≤ r) (hb : z.2 ∉ narrowBad m M i r X)
    (he : NarrowError m b L M n i r X z) :
    sideRoots (gapPoints L n b z) n σ (groupBand m L M i) < r := by
  let D := groupDrops m L M n i z
  let I := testLayers i r (thinDepth r)
  change 10*D.card ≤ r at hd
  have hs : 3*D.card+r/4 ≤ r := by omega
  have hw : 0 < m i := by linarith [all_scales hp (by linarith [g.large]) i]
  have hc : 2*r < refCount m M i (thinDepth r) z.2 :=
    lt_of_not_ge (fun h => hb (Or.inl (Or.inl (Or.inl h))))
  obtain ⟨f,hf⟩ := top_exists (m i) (visibleSites (m i) X r I z.2)
  have ht := TopSite.narrow (d:=thinDepth r) (e:=nearbyDepth r) (I:=I) (D:=D)
    g hp hr hl hx hu hr.thin le_rfl hz.raw hσ (thin_spacing hr.toRateScale hl) hf
    (Finset.Subset.refl _) (fun h => hb (Or.inl (Or.inr h))) (by omega) hs
  have hh := he _ _ hr.thin le_rfl hr.pad_le (by have := hr.thin; omega) f hf σ hσ
  have hv := sparse_of_good hw (zero_le_one.trans hx) (rate_pos r (-50))
    (z:=z.2) (I:=I) (r:=r) (fun h => hb (Or.inl (Or.inl (Or.inr h))))
    (Finset.image_mono _ (visible_box hw (zero_le_one.trans hx))) (hf.label_card i)
  have hj := ht.sparse_upper (m:=m) (i:=i) hw (hh.mono hs) hv (by have := g.base; omega) hd
  exact Nat.cast_lt.mpr hj

end KacChapterSeven
