import KacChapterSeven.LayerExpansion

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 Polynomial

def sliceEval (m b : Path) (L : ℝ) (M i r d e : ℕ) (z : GapWorld) (P : ℝ[X]) (σ s : ℝ) :=
  ∑ p ∈ sliceSites m L M i r d e z, siteEval (m i) L s P b σ z.2 p

def PrefixBound (m b : Path) (L : ℝ) (n k i : ℕ) (z : GapWorld)
    (P : ℝ[X]) (σ s W J : ℝ) :=
  |kernelSum (m i) L s P n (prefixTerms b σ (sampledTable L n z) (firstLayer k))| ≤
    errorScale |b i| W J/2

variable {P : ℝ[X]} {s W J R σ : ℝ} {d e : ℕ} {p : MarkIndex}
variable {m b : Path} {L : ℝ} {M n k i r₀ r l : ℕ} {z : GapWorld}
  (h : ErrorSetup m b L M n k i r₀ r)

include h

theorem ErrorSetup.slice_eval (a : LayerPolicy M r d e L J)
    (P : ℝ[X]) (σ s : ℝ) (z : GapWorld) :
    (∑ p ∈ sliceSites m L M i r d e z, siteEval (m i) L s P b σ (sampledTable L n z) p)
      = sliceEval m b L M i r d e z P σ s := by
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hl,hx,_⟩ := h.slice_mem.mp hp
  rw [siteEval,siteEval,signedTerm,signedTerm,amplitudeAt,amplitudeAt,
    h.box_entry (slice_sub a.depth a.top hl) hx.2]

theorem ErrorSetup.approx (a : LayerPolicy M r d e L J)
    (hk : KernelBound P L s W (windowWidth M r L) r e) (hz : GroupSample m b L n z)
    (hs : |σ| = 1) (hd : filterPoly (groupDrops m L M n i z) (sitePosition (m i)) ∣ P)
    (hf : allowanceF m L r₀ n i z < r) (hu : PrefixBound m b L n k i z P σ s W J) :
    |groupEval (m i) L (polyPath (m i) P (fun j => σ^j*gapPoints L n b z j)) n s -
      sliceEval m b L M i r d e z P σ s| ≤ errorScale |b i| W J := by
  have ht : firstLayer k ≤ groupCutoff L n := by
    have := h.cutoff; have := h.scale.index.1; omega
  have hb := errorScale_nn (abs_nonneg (b i)) hk.nn J
  have hw := h.slice_subset (z:=z) a.depth a.top
  let F := siteEval (m i) L s P b σ (sampledTable L n z)
  have he := h.sites_sum (F:=F) hf (S:=recentSites L n k z \ sliceSites m L M i r d e z)
    Finset.sdiff_subset hb (fun p hp => h.omitted_term a hk hz hs hd
      (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2)
  unfold recentSites at hw
  rw [kernel_eq,h.expand ht hz,←h.slice_eval a,add_sub_assoc,
    ←Finset.sum_sdiff_eq_sub hw]
  exact (abs_add_le _ _).trans ((add_le_add hu he).trans (by linarith only [hb]))

theorem ErrorSetup.prefix_error (a : LayerPolicy M r d e L J)
    (hk : KernelBound P L s W (windowWidth M r L) r e) (hz : GroupSample m b L n z)
    (hs : |σ| = 1) (hd : filterPoly (groupDrops m L M n i z) (sitePosition (m i)) ∣ P)
    (hf : allowanceF m L r₀ n i z < r) :
    |groupEval (m i) L (polyPath (m i) P ((fun j => σ^j*gapPoints L n b z j) -
        samplePrefix b L n (i+nearbyDepth r+1) σ z)) n s| ≤ errorScale |b i| W (J+r)/4 := by
  let S := sampledSites L n (Finset.Ico (i+nearbyDepth r+1) (groupCutoff L n)) z
  have hu (p) (hp : p ∈ S) : i+nearbyDepth r < p.1 :=
    (Finset.mem_Ico.mp (sampled_mem.mp hp).1).1
  have ht : S ⊆ recentSites L n k z := by
    intro p hp
    obtain ⟨hl,hp⟩ := sampled_mem.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hl
    exact sampled_mem.mpr ⟨Finset.mem_Ico.mpr ⟨by have := h.scale.index.1; omega,hb⟩,hp⟩
  rw [kernel_eq,show ∀ v w : Path, kernelSum (m i) L s P n (v-w) =
    kernelSum (m i) L s P n v - kernelSum (m i) L s P n w by
      intro v w; simp only [kernelSum,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib],
    h.expand h.cutoff hz]
  change |(_ + _) - kernelSum (m i) L s P n
    (prefixTerms b σ (sampledTable L n z) (i+nearbyDepth r+1))| ≤ _
  rw [add_sub_cancel_left]
  exact h.sites_sum hf ht (errorScale_nn (abs_nonneg _) hk.nn _)
    (fun p hp => h.future_term a hk hz hs hd (ht hp) (hu p hp) le_rfl)

end KacChapterSeven
