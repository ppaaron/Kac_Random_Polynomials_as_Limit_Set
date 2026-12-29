import KacChapterSeven.SiteAmplitude

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def layerSlice (i d e : ℕ) := Finset.Icc (i-d) (i+e)
def baseTop (M r d u : ℕ) := min (groupPad M+d+u) (nearbyDepth r)

variable {M n k r i d e u : ℕ} {w X L : ℝ} {z : MarkTable}
  {m b : Path} {f : ℝ → MarkIndex}

theorem slice_sub (hd : d ≤ nearbyDepth r) (he : e ≤ nearbyDepth r) :
    layerSlice i d e ⊆ nearLayers i r :=
  Finset.Icc_subset_Icc (Nat.sub_le_sub_left hd _) (Nat.add_le_add_left he i)

theorem base_label {l : ℕ} (hl : l ∈ layerSlice i (baseDepth M r d u) (baseTop M r d u)) :
    (l:ℝ)-i ∈ labelInterval M (groupPad M) d u := by
  obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hl
  unfold baseDepth referenceDepth at ha
  unfold baseTop at hb
  refine Finset.mem_image.mpr ⟨l+(M+groupPad M+d+u)-i,
    Finset.mem_range.mpr (by unfold labelAllowance; omega),?_⟩
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

theorem reference_visible (hw : 0 < m i) (hx : 1 ≤ X) (hc : 1/(r:ℝ)^1000 ≤ refPoint M)
    {p : MarkIndex} (hp : p ∈ occupied (referenceSites m M i d) z) :
    p ∈ visibleSites (m i) X r (layerSlice i d e) z ∧ p.1 = i-d ∧
      groupLength M*sitePosition (m i) p ≤ 1/8 := by
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hp
  have hh := refPoint_pos M
  obtain ⟨hl,hu,hv⟩ := (siteWindow_mem hw (by positivity : 0 ≤ 2*refPoint M)).mp ha
  exact ⟨(visible_mem hw (by linarith)).mpr
    ⟨Finset.mem_Icc.mpr ⟨hl.ge,by omega⟩,⟨hc.trans hu,hv.trans ((refPoint_small M).trans hx)⟩,hb⟩,
    hl,refPoint_test hv⟩

theorem TopSite.references (hw : 0 < m i) (hx : 1 ≤ X) (hc : 1/(r:ℝ)^1000 ≤ refPoint M)
    (h : TopSite (m i) (visibleSites (m i) X r (layerSlice i d e) z) f)
    (hn : 2*u < refCount m M i d z) :
    ∃ R ⊆ siteList (m i) X r (layerSlice i d e) z, 2*u < R.card ∧
      ∀ x ∈ R, -(d:ℝ) ≤ siteLabel i f x ∧ groupLength M*x ≤ 1/8 := by
  let A := occupied (referenceSites m M i d) z
  have hv (p) (hp : p ∈ A) := reference_visible (e:=e) hw hx hc hp
  refine ⟨A.image (sitePosition (m i)),Finset.image_mono _ (fun p hp => (hv p hp).1),?_,?_⟩
  · rw [Finset.card_image_of_injOn (fun p hp q hq he =>
      Prod.ext ((hv p hp).2.1.trans (hv q hq).2.1.symm) (position_eq hw he))]
    exact hn
  intro x hm
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hm
  refine ⟨?_,(hv p hp).2.2⟩
  have he := h.high p (hv p hp).1
  have hh : i ≤ (f (sitePosition (m i) p)).1+d := by have := (hv p hp).2.1; omega
  unfold siteLabel
  have hb := Nat.cast_le (α:=ℝ) |>.mpr hh
  rw [Nat.cast_add] at hb
  linarith only [hb]

theorem reference_charge_le (m : Path) (M r : ℕ) (z : GapWorld) (i : ℕ) :
    referenceCharge m M r z i ≤ nearbyDepth r := by
  classical
  unfold referenceCharge thresholdCharge
  exact Finset.sup_le (fun j hj => (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2)

end KacChapterSeven
