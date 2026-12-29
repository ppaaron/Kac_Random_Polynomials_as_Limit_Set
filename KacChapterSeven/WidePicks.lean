import KacChapterSeven.FlagCases

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

variable {M n i k r : ℕ} {m b : Path} {L Y : ℝ} {z : GapWorld} {f : ℝ → MarkIndex}

def wideSites (m : Path) (i r : ℕ) (Y : ℝ) (z : GapWorld) :=
  visibleSites (m i) (2*Y) r (nearLayers i r) z.2

def wideList (m : Path) (i r : ℕ) (Y : ℝ) (z : GapWorld) :=
  siteList (m i) (2*Y) r (nearLayers i r) z.2

def WideError (m b : Path) (L : ℝ) (M n i r : ℕ) (Y : ℝ) (z : GapWorld) :=
  ∀ f, TopSite (m i) (wideSites m i r Y z) f →
    GroupData m b L i n r (i+nearbyDepth r+1) (wideList m i r Y z) (siteLabel i f)
      (groupDrops m L M n i z) (sitePosition (m i)) (3*groupLength M)
      (1000*Real.log r) (-(r:ℝ)) z

theorem TopSite.pick (g : GroupScale L n i k r) (hp : InwardParameters L m b)
    (hy : 0 ≤ Y) (hu : 2*Y ≤ (r:ℝ)^2)
    (ht : TopSite (m i) (wideSites m i r Y z) f)
    {E : Set GapWorld} (he : ∀ y ∈ E, wideSites m i r Y y = wideSites m i r Y z) :
    PrefixPicks m b L n (i+nearbyDepth r+1) (m i) |b i| (siteLabel i f)
        (wideList m i r Y z) f E ∧
      ∀ x ∈ wideList m i r Y z, i-nearbyDepth r ≤ (f x).1 := by
  have hw : 0 < m i := by linarith [all_scales hp (by linarith [g.large]) i]
  have hv (x) (hx : x ∈ wideList m i r Y z) :=
    (visible_mem hw (by positivity : 0 ≤ 2*Y)).mp (ht.mem x hx)
  have hh (x) (hx : x ∈ wideList m i r Y z) :=
    g.within hp ((hv x hx).2.1.2.trans hu)
  refine ⟨⟨fun x hx => g.available hp (g.near (hv x hx).1).1 (hh x hx).2,
    fun x hx => Nat.lt_succ_of_le (Finset.mem_Icc.mp (hv x hx).1).2,fun x hx => (hh x hx).1,
    fun x hx => ht.exactPos x hx,fun x hx => g.index.amp_ratio (g.near (hv x hx).1) hp g.large,
    ?_⟩,fun x hx => (Finset.mem_Icc.mp (hv x hx).1).1⟩
  intro x hx y hy
  have ht' : f x ∈ wideSites m i r Y y := by rw [he y hy]; exact ht.mem x hx
  exact (Finset.mem_filter.mp ht').2

theorem wide_eq {y : GapWorld} (h : wideSites m i r Y y = wideSites m i r Y z) :
    wideList m i r Y y = wideList m i r Y z := congrArg (Finset.image (sitePosition (m i))) h

end KacChapterSeven
