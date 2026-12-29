import KacChapterSeven.WideBudget

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

variable {M n i k r : ℕ} {m b : Path} {L Y : ℝ} {z : MarkTable} {f : ℝ → MarkIndex}

theorem RateScale.small_grid (h : RateScale r) :
    siteFloor r ≤ ratePower r (-80000) ∧ 2*ratePower r (-80000) ≤ 1/(r:ℝ)^6 ∧
      1/(r:ℝ)^6 ≤ 1 := by
  have hr : (1:ℝ) ≤ r := by linarith [h.r_ge]
  refine ⟨?_,?_,one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ hr) |>.trans_eq (by norm_num)⟩
  · rw [siteFloor,h.inv]
    exact rate_mono _ (by norm_num)
  rw [h.inv]
  exact (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 10^10)
    (rate_pos r (-80000)).le).trans (h.step (by norm_num))

theorem TopSite.mesh (g : GroupScale L n i k r) (hp : InwardParameters L m b)
    (h : RateScale r) (hy : 1 ≤ Y)
    (ht : TopSite (m i) (visibleSites (m i) (2*Y) r (nearLayers i r) z) f)
    (hb : z ∉ wideBad m i r Y) {x : ℝ} (hx : x ∈ Icc 0 Y) :
    ∃ y ∈ siteList (m i) (2*Y) r (nearLayers i r) z, y ∈ Icc x (x+1/(r:ℝ)^6) ∧
      -(gridDepth r:ℝ) ≤ siteLabel i f y := by
  have hw : 0 < m i := by linarith [all_scales hp (by linarith [g.large]) i]
  obtain ⟨p,hl,hp,hd,ha,hc⟩ := mesh_hit (l:=i-gridDepth r) (z:=z) hw
    (rate_pos r (-80000)) (fun h => hb (Or.inl h)) hx
  obtain ⟨hs,hu,hv⟩ := h.small_grid
  have hj : p.1 ∈ nearLayers i r := hl.symm ▸ (g.back h.grid).2
  have hm : p ∈ visibleSites (m i) (2*Y) r (nearLayers i r) z :=
    (visible_mem hw (by linarith)).mpr
      ⟨hj,⟨hs.trans hd,by linarith only [hx.2,hu,hv,hc,hy]⟩,hp⟩
  refine ⟨_,Finset.mem_image_of_mem _ hm,⟨ha,by linarith only [hu,hc]⟩,?_⟩
  have hd' := Nat.cast_le (α:=ℝ) |>.mpr (ht.high p hm)
  rw [hl,Nat.cast_sub (g.back h.grid).1] at hd'
  unfold siteLabel
  linarith only [hd']

theorem TopSite.wide (g : GroupScale L n i k r) (hp : InwardParameters L m b)
    (h : WindowSize M r) (hl : L ≤ ratePower r 10100) (hy : Y = windowWidth M r L)
    (ht : TopSite (m i) (visibleSites (m i) (2*Y) r (nearLayers i r) z) f)
    (hb : z ∉ wideBad m i r Y) :
    PeakMesh (siteList (m i) (2*Y) r (nearLayers i r) z) (siteLabel i f) r L
      (3*groupLength M) Y (-(gridDepth r:ℝ)) (nearbyDepth r) := by
  subst Y
  have hw : 0 < m i := by linarith [all_scales hp (by linarith [g.large]) i]
  have hh := h.wide g.large
  have hy := zero_lt_one.trans_le hh
  have hL : 0 < L := by linarith [g.large]
  refine ⟨by have := g.base; omega,hL,hy,WindowSize.cutoff M r hL,
    hl.trans ((rate_mono _ (by norm_num : (10100:ℝ) ≤ 10000*(2:ℕ))).trans_eq (h.pow 2)),
    h.resolution,?_,fun _ hx => ht.mesh g hp h.toRateScale hh hb hx⟩
  intro x hx
  have hv := (visible_mem hw (by positivity)).mp (ht.mem x hx)
  have hs := Nat.cast_le (α:=ℝ) |>.mpr (Finset.mem_Icc.mp hv.1).2
  rw [Nat.cast_add] at hs
  refine ⟨?_,by unfold siteLabel; linarith only [hs]⟩
  rw [←ht.exactPos x hx]
  exact ⟨position_nn hw _,hv.2.1.2⟩

end KacChapterSeven
