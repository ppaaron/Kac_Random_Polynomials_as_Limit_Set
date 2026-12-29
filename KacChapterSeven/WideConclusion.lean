import KacChapterSeven.WidePicks

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

variable {M n k r r₀ i : ℕ} {L Y : ℝ} {m b : Path}

def widePremise (m b : Path) (L : ℝ) (M n i r₀ r : ℕ) (Y : ℝ) (z : GapWorld) :=
  GroupSample m b L n z ∧ 10*allowanceD m L M n i z ≤ r ∧ allowanceF m L r₀ n i z < r ∧
    z.2 ∉ wideBad m i r Y

theorem wide_exception (g : GroupScale L n i k r) (hp : InwardParameters L m b)
    (h : WindowSize M r) (hl : L ≤ ratePower r 10100) (hy : Y = windowWidth M r L)
    (he : ∀ z, widePremise m b L M n i r₀ r Y z → WideError m b L M n i r Y z)
    (R : Measure GapArray) [IsProbabilityMeasure R] :
    ∃ W, LayerEvent (R.prod (tableLaw m)) (i-nearbyDepth r) (i+nearbyDepth r+1)
      W ((highRate r)^2) ∧
      ∀ z, widePremise m b L M n i r₀ r Y z → z ∉ W →
        groupCount m L M n i (gapPoints L n b z) < r := by
  letI := table_probability (all_scales hp (by linarith [g.large]))
  let S := markRectangle (groupCutoff L n) n
  let T := nearLayers i r ×ˢ degreeWindow (m i) (siteFloor r) (2*Y)
  apply flag_cases (S ∪ T) _ _ (sq_nonneg _)
  intro z hz E hE hF hG
  have hv (y) (hh : y ∈ E) : wideSites m i r Y y = wideSites m i r Y z :=
    occupied_eq (flagPattern_mono (Finset.subset_union_right (s₁:=S) (s₂:=T)) (hG y hh))
  have hd (y) (hh : y ∈ E) : groupDrops m L M n i y = groupDrops m L M n i z :=
    earlyPairs_eq (flagPattern_mono (Finset.subset_union_left (s₁:=S) (s₂:=T)) (hG y hh))
  obtain ⟨f,hf⟩ := top_exists (m i) (wideSites m i r Y z)
  have ht := TopSite.large_test g hp h hl hy hf hz.2.2.2
  have hw : 0 < m i := by linarith [all_scales hp (by linarith [g.large]) i]
  have hu : 2*Y ≤ (r:ℝ)^2 := hy.symm ▸ (h.width g.large).2
  obtain ⟨ha,hb⟩ := hf.pick g hp ht.mesh.width.le hu hv
  have hc : (groupDrops m L M n i z).card ≤ r/10 := by
    change allowanceD m L M n i z ≤ r/10
    have := hz.2.1
    omega
  obtain ⟨W,hW,hW'⟩ := ht.exception (F:=groupDrops m L M n i z) (q:=sitePosition (m i))
    hp g.large (zero_lt_one.trans_le g.hh) (g.index.nonzero hp g.large) hc
    (fun p _ => position_nn hw p) h.jet_depth (h.trunc_loss ht.mesh.width.le hu) ha hE hF hb R
  refine ⟨W,hW.mono h.jet_price,?_⟩
  intro y hh hf' h'
  have hty : TopSite (m i) (wideSites m i r Y y) f := by rw [hv y hh]; exact hf
  have hhy := he y hf' f hty
  rw [hd y hh,wide_eq (hv y hh)] at hhy
  exact hW' _ h' hhy

theorem wide_test (g : GroupScale L n i k r) (hp : InwardParameters L m b)
    (h : WindowSize M r) (hl : L ≤ ratePower r 10100) (hy : Y = windowWidth M r L)
    (hr : r₀ < r) (he : ∀ z, widePremise m b L M n i r₀ r Y z → WideError m b L M n i r Y z)
    (R : Measure GapArray) [IsProbabilityMeasure R] :
    groupTest m b L M n i r₀ r R (referenceEvents m M r₀) := by
  subst Y
  obtain ⟨hw,hp'⟩ := g.wide_price hp h.toRateScale (zero_le_one.trans (h.wide g.large))
    (h.width g.large).2
  obtain ⟨W,hW,hW'⟩ := wide_exception g hp h hl rfl he R
  refine ⟨_,⟨(Real.exp_pos _).le,_,W,rfl,hw,hp',hW⟩,?_⟩
  intro z hz hd hf hb
  exact ⟨hW' z ⟨hz,hd,hf,fun h => hb (Or.inl h)⟩ (fun h => hb (Or.inr h)),
    fun h => (hr.ne' h).elim⟩

end KacChapterSeven
