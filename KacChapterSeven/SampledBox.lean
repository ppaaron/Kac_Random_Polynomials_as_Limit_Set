import KacChapterSeven.SiteTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def recentSites (L : ℝ) (n k : ℕ) (z : GapWorld) :=
  sampledSites L n (Finset.Ico (firstLayer k) (groupCutoff L n)) z

def sliceSites (m : Path) (L : ℝ) (M i r d e : ℕ) (z : GapWorld) :=
  visibleSites (m i) (2*windowWidth M r L) r (layerSlice i d e) z.2

variable {m b : Path} {L : ℝ} {M n k i r₀ r l : ℕ} {z : GapWorld}
  (h : ErrorSetup m b L M n k i r₀ r)

include h

theorem ErrorSetup.cutoff : i+nearbyDepth r+1 ≤ groupCutoff L n := by
  have he : firstLayer (k+1) ≤ groupCutoff L n :=
    first_strict.monotone (by have := h.clusters; omega)
  rw [firstLayer] at he
  have := h.scale.interior.2
  omega

theorem ErrorSetup.box_entry {p : MarkIndex} (ha : p.1 ∈ nearLayers i r)
    (hx : sitePosition (m i) p ≤ 2*windowWidth M r L) (z : GapWorld) :
    tableEntry p (sampledTable L n z) = tableEntry p z.2 :=
  splice_available h.par h.scale.large (zero_lt_one.trans_le h.scale.hh) z
    (h.scale.available h.par (h.scale.near ha).1
      (h.scale.within h.par (hx.trans h.width.2)).2)

theorem ErrorSetup.slice_mem {p : MarkIndex} {d e : ℕ} :
    p ∈ sliceSites m L M i r d e z ↔ p.1 ∈ layerSlice i d e ∧
      sitePosition (m i) p ∈ Icc (siteFloor r) (2*windowWidth M r L) ∧ flagAt p z.2 = 1 :=
  visible_mem (h.positive i) (by linarith only [h.width.1])

theorem ErrorSetup.slice_subset {d e : ℕ} (hd : d ≤ nearbyDepth r) (he : e ≤ nearbyDepth r) :
    sliceSites m L M i r d e z ⊆ recentSites L n k z := by
  intro p hp
  obtain ⟨hl,hx,hf⟩ := h.slice_mem.mp hp
  have ha := slice_sub hd he hl
  have hb := (h.scale.near ha).1
  have hc := (Finset.mem_Icc.mp ha).2
  have hh : p.1 < groupCutoff L n := by have := h.cutoff; omega
  refine sampled_mem.mpr ⟨Finset.mem_Ico.mpr ⟨hb,hh⟩,
    (h.scale.within h.par (hx.2.trans h.width.2)).1,?_⟩
  rw [flagAt,h.box_entry ha hx.2]
  exact hf

theorem ErrorSetup.omitted {d e : ℕ} {p : MarkIndex} (hd : d ≤ nearbyDepth r)
    (he : e ≤ nearbyDepth r) (ha : p ∈ recentSites L n k z)
    (hs : p ∉ sliceSites m L M i r d e z) (hl : p.1 ∈ layerSlice i d e)
    (hn : ¬earlyMask m M i p) :
    2*windowWidth M r L < sitePosition (m i) p := by
  have ht := slice_sub hd he hl
  by_contra! hx
  have hu := (sampled_mem.mp ha).2.2
  rw [flagAt,h.box_entry ht hx] at hu
  exact hs (h.slice_mem.mpr ⟨hl,⟨le_of_not_gt (fun hh => hn (h.floor_mask ht hh)),hx⟩,hu⟩)

end KacChapterSeven
