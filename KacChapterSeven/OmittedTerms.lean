import KacChapterSeven.SampledBox

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 Polynomial

variable {P : ℝ[X]} {s W J R σ : ℝ} {d e : ℕ} {p : MarkIndex}
variable {m b : Path} {L : ℝ} {M n k i r₀ r l : ℕ} {z : GapWorld}
  (h : ErrorSetup m b L M n k i r₀ r)

include h

theorem ErrorSetup.dropped_term
    (hk : KernelBound P L s W (windowWidth M r L) r e)
    (hd : filterPoly (groupDrops m L M n i z) (sitePosition (m i)) ∣ P)
    (ha : p ∈ recentSites L n k z) (he : earlyMask m M i p) (σ J : ℝ) :
    |siteEval (m i) L s P b σ (sampledTable L n z) p| ≤ errorScale |b i| W J *
      Real.exp (-sitePenalty m i r (windowWidth M r L) p) := by
  rw [siteEval,kernelVal,h.early_zero ha hd he,zero_mul,mul_zero,abs_zero]
  exact mul_nonneg (errorScale_nn (abs_nonneg _) hk.nn _) (Real.exp_pos _).le

theorem ErrorSetup.future_term (a : LayerPolicy M r d e L J)
    (hk : KernelBound P L s W (windowWidth M r L) r e) (hz : GroupSample m b L n z)
    (hs : |σ| = 1) (hd : filterPoly (groupDrops m L M n i z) (sitePosition (m i)) ∣ P)
    (ha : p ∈ recentSites L n k z) (hl : i+nearbyDepth r < p.1) (hr : R ≤ r) :
    |siteEval (m i) L s P b σ (sampledTable L n z) p| ≤ errorScale |b i| W (J+R) *
      Real.exp (-sitePenalty m i r (windowWidth M r L) p) := by
  by_cases he : earlyMask m M i p
  · exact h.dropped_term hk hd ha he _ _
  have hx := lt_of_not_ge (fun ht => he (h.mask_far hl ht))
  have hg := layerGap_nn m i p.1
  have hy : windowWidth M r L ≤ sitePosition (m i) p := by linarith only [hg,hx,h.width.1]
  exact h.tail_term hk hz hs (Finset.mem_Ico.mp (sampled_mem.mp ha).1).1 (Or.inl hy)
    (h.tail_cost a (by linarith only [hg,hx,h.width.1]) hy hr)

theorem ErrorSetup.omitted_term (a : LayerPolicy M r d e L J)
    (hk : KernelBound P L s W (windowWidth M r L) r e) (hz : GroupSample m b L n z)
    (hs : |σ| = 1) (hd : filterPoly (groupDrops m L M n i z) (sitePosition (m i)) ∣ P)
    (ha : p ∈ recentSites L n k z) (hu : p ∉ sliceSites m L M i r d e z) :
    |siteEval (m i) L s P b σ (sampledTable L n z) p| ≤ errorScale |b i| W J *
      Real.exp (-sitePenalty m i r (windowWidth M r L) p) := by
  have hb := (Finset.mem_Ico.mp (sampled_mem.mp ha).1).1
  by_cases ht : earlyMask m M i p
  · exact h.dropped_term hk hd ha ht _ _
  have hr := Nat.cast_nonneg (α:=ℝ) r
  rcases lt_or_ge p.1 (i-d) with hl|hl
  · simpa only [add_zero] using h.lower_term a hk hz hs hb hl
  rcases lt_or_ge (i+nearbyDepth r) p.1 with hj|hj
  · simpa only [add_zero] using h.future_term a hk hz hs hd ha hj hr
  rcases lt_or_ge (i+e) p.1 with hv|hv
  · have he : e < nearbyDepth r := by omega
    have hx := lt_of_not_ge (fun ht' => ht (h.mask_base (a.short he).1 hv ht'))
    simpa only [add_zero] using h.tail_term hk hz hs hb (Or.inr he) (h.short_cost a he hv hx.le)
  have he := h.omitted a.depth a.top ha hu (Finset.mem_Icc.mpr ⟨hl,hv⟩) ht
  have hy : windowWidth M r L ≤ sitePosition (m i) p := by linarith only [he,h.width.1]
  have hg := (h.near_dist (slice_sub a.depth a.top (Finset.mem_Icc.mpr ⟨hl,hv⟩))).2
  have hh : 100*layerGap m i p.1 ≤ sitePosition (m i) p := by
    linarith only [hg,h.large_width.1,hy,h.size.level]
  simpa only [add_zero] using h.tail_term hk hz hs hb (Or.inl hy) (h.tail_cost a hh hy hr)

end KacChapterSeven
