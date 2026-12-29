import KacChapterSeven.NarrowError

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

variable {M n k r i : ℕ} {L X σ : ℝ} {m b : Path} {z : GapWorld}

theorem NarrowError.sharp (g : GroupScale L n i k r) (hp : InwardParameters L m b)
    (hr : WindowSize M r) (hl : ratePower r 10100 ≤ L)
    (hx : 1 ≤ X) (hu : X ≤ ratePower r 4)
    (hz : GroupSample m b L n z) (hσ : |σ| = 1)
    (hd : 10*allowanceD m L M n i z ≤ r) (hb : z.2 ∉ narrowBad m M i r X)
    (hc : NarrowSpacing r L (Real.exp (-ratePower r 5000000)) (ratePower r 5000000))
    (he : NarrowError m b L M n i r X z) :
    sideRoots (gapPoints L n b z) n σ (groupBand m L M i) ≤
      1.002*M+12*allowanceD m L M n i z+2*referenceCharge m M r z i := by
  let D := groupDrops m L M n i z
  let u := referenceCharge m M r z i
  let d := baseDepth M r D.card u
  let e := baseTop M r D.card u
  let I := layerSlice i d e
  change 10*D.card ≤ r at hd
  have hs := hr.base_count hd (reference_charge_le m M r z i)
  have hw : 0 < m i := by linarith [all_scales hp (by linarith [g.large]) i]
  have hn := baseDepth_count (m:=m) (M:=M) (i:=i) (z:=z) (by omega : D.card ≤ r)
    (fun h => hb (Or.inr (Or.inl h)))
  obtain ⟨f,hf⟩ := top_exists (m i) (visibleSites (m i) X r I z.2)
  have ha : d ≤ nearbyDepth r := min_le_right _ _
  have ha' : e ≤ nearbyDepth r := min_le_right _ _
  have hc' := slice_sub (i:=i) ha ha'
  have ht := TopSite.narrow (D:=D) g hp hr hl hx hu ha ha' hz.raw hσ hc hf
    hc' (fun h => hb (Or.inr (Or.inr h))) hn hs
  have hl' : groupPad M ≤ e := le_min (by omega) hr.pad_le
  have he' : d ≤ M+e := by unfold d e baseDepth referenceDepth baseTop; omega
  have hh := he _ _ ha ha' hl' he' f hf σ hσ
  have hx' := zero_le_one.trans hx
  have hv := (visible_control (r:=r) (H:=ratePower r 5000000) (z:=z.2) hw hx' hc'
    (fun h => hb (Or.inr (Or.inr h)))).1
  have hsp := hv.spaced (δ:=Real.exp (-ratePower r 5000000))
    (by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]; linarith)
  have hj := ht.sharp_upper (m:=m) (i:=i) (W:=∅) hw (hh.mono hs) hsp
    (fun x hx => Or.inl (base_label (r:=r) (i:=i)
      ((visible_mem hw hx').mp (hf.mem _ hx)).1)) hr.pad
  rw [Finset.card_empty,Nat.cast_zero,add_zero] at hj
  refine hj.trans ?_
  change 1.002*M+5*D.card+2*(u:ℝ) ≤ 1.002*M+12*D.card+2*(u:ℝ)
  linarith only [Nat.cast_nonneg (α:=ℝ) D.card]

end KacChapterSeven
