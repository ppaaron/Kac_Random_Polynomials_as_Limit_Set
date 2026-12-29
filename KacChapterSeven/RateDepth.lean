import KacChapterSeven.RateWindow

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def thinDepth (r : ℕ) := ⌈10010/41000*Real.log r⌉₊
def gridDepth (r : ℕ) := ⌈5*Real.log r⌉₊
def testLayers (i r d : ℕ) := Finset.Icc (i-d) (i+nearbyDepth r)

variable {M r i k n d : ℕ} {L : ℝ} {m b : Path}

theorem RateScale.thin (h : RateScale r) : thinDepth r ≤ nearbyDepth r := by
  exact Nat.ceil_mono (by linarith only [h.level] :
    10010/41000*Real.log r ≤ 100*Real.log r)

theorem RateScale.grid (h : RateScale r) : gridDepth r ≤ nearbyDepth r := by
  exact Nat.ceil_mono (by linarith only [h.level] : 5*Real.log r ≤ 100*Real.log r)

theorem RateScale.layer_card (h : RateScale r) (hd : d ≤ nearbyDepth r) (i : ℕ) :
    ((testLayers i r d).card:ℝ) ≤ ratePower r 1 := by
  have hc : (testLayers i r d).card ≤ 2*nearbyDepth r+1 := by
    rw [testLayers,Nat.card_Icc]
    omega
  refine (Nat.cast_le.mpr hc).trans ?_
  push_cast
  linarith only [h.slow,h.level,h.deep]

theorem testLayers_sub (hd : d ≤ nearbyDepth r) : testLayers i r d ⊆ nearLayers i r :=
  Finset.Icc_subset_Icc (Nat.sub_le_sub_left hd _) le_rfl

theorem testLayers_range (hd : d ≤ nearbyDepth r) :
    testLayers i r d ⊆ Finset.Ico (i-nearbyDepth r) (i+nearbyDepth r+1) := by
  intro j hj
  obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp (testLayers_sub hd hj)
  exact Finset.mem_Ico.mpr ⟨ha,Nat.lt_succ_of_le hb⟩

theorem GroupScale.intensity (g : GroupScale L n i k r) (hp : InwardParameters L m b)
    (h : RateScale r) (hd : d ≤ nearbyDepth r) :
    siteIntensity m (m i) (testLayers i r d) ≤ ratePower r 1 * Real.exp (4.1*d) := by
  have hl := (g.back hd).1
  have hv (l) (hm : l ∈ testLayers i r d) : m i / m l ≤ Real.exp (4.1*d) := by
    rw [←g.back_ratio hp hd]
    have hs := all_scales hp (by linarith [g.large])
    exact div_le_div_of_nonneg_left (by linarith [hs i]) (by linarith [hs (i-d)])
      (sixty_mono hp g.large (Finset.mem_Icc.mp hm).1)
  unfold siteIntensity
  refine (Finset.sum_le_sum hv).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h.layer_card hd i) (Real.exp_pos _).le

theorem GroupScale.thin_intensity (g : GroupScale L n i k r) (hp : InwardParameters L m b)
    (h : RateScale r) :
    siteIntensity m (m i) (testLayers i r (thinDepth r)) ≤ ratePower r 10016 := by
  refine (g.intensity hp h h.thin).trans (rate_prod le_rfl ?_ (Real.exp_pos _).le
    (by norm_num : (1:ℝ)+10015 ≤ 10016))
  unfold ratePower thinDepth
  rw [Real.exp_le_exp]
  linarith only [h.level,Nat.ceil_lt_add_one (show 0 ≤ 10010/41000*Real.log r by linarith [h.level])]

theorem GroupScale.full_intensity (g : GroupScale L n i k r) (hp : InwardParameters L m b)
    (h : RateScale r) :
    siteIntensity m (m i) (nearLayers i r) ≤ ratePower r 4200000 := by
  refine (g.intensity hp h (le_refl (nearbyDepth r))).trans
    (rate_prod le_rfl ?_ (Real.exp_pos _).le (by norm_num : (1:ℝ)+4199999 ≤ 4200000))
  unfold ratePower
  rw [Real.exp_le_exp]
  linarith only [h.deep,h.level]

end KacChapterSeven
