import KacChapterSeven.SliceWeights

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 Polynomial

variable {m b : Path} {L : ℝ} {M n k i r₀ r l : ℕ} {z : GapWorld}
  (h : ErrorSetup m b L M n k i r₀ r)

include h

theorem ErrorSetup.narrow_verified (hz : GroupSample m b L n z)
    (hf : allowanceF m L r₀ n i z < r) (hl : ratePower r 10100 ≤ L) :
    NarrowError m b L M n i r (2*windowWidth M r L) z := by
  intro d e hd he ha hu f ht σ hσ U q hU hq s hs
  let D := groupDrops m L M n i z
  let pos := sitePosition (m i)
  let P := filterPoly D pos * filterPoly U q
  let V := sliceSites m L M i r d e z
  have hP : KernelBound P L s 1 (windowWidth M r L) r e :=
    narrow_kernel (fun p _ => position_nn (h.positive _) p) (fun j hj => (hq j hj).1)
      hU h.size.toRateScale hl hs.1
  have hi (x) (hx : x ∈ V.image pos) :
      |b (f x).1| = |b i| *Real.exp (L*siteLabel i f x) := by
    have hn := h.scale.near (slice_sub hd he (h.slice_mem.mp (ht.mem x hx)).1)
    exact h.scale.index.amp_ratio hn h.par h.scale.large
  have hv := grouped_weights (s:=s) σ z.2 D pos U q h.amp hi
  have hg := h.size.thin_policy hl hd he ha hu
  have hg' : s ∈ Icc (1/3) (3*groupLength M) := by
    obtain ⟨hs,hs'⟩ := hs
    constructor <;> linarith
  have hx := h.approx hg hP hz hσ (dvd_mul_right _ (filterPoly U q)) hf
    (h.prefix_bound hg hP hg' hz hσ)
  rw [filters_as_poly]
  change |groupEval (m i) L (polyPath (m i) P _) n s / |b i| -
    ∑ x ∈ V.image pos, weightedMark D pos U q L s (siteAmp (m i) V f b σ z.2)
      (siteLabel i f) x| ≤ _
  rw [hv,←sub_div,abs_div,abs_abs,div_le_iff₀ h.amp]
  refine hx.trans_eq ?_
  rw [errorScale,mul_one,show -(L*((d:ℝ)+1/2)) = L*(-(d:ℝ)-1/2) by ring,mul_comm]

end KacChapterSeven
