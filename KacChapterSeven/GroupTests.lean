import KacChapterSeven.GroupSample

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def groupTest (m b : Path) (L : ℝ) (M n i r₀ r : ℕ) (R : Measure GapArray)
    (U : ℕ × ℕ → Set GapWorld) :=
  ∃ E, BadWindow m R (i-nearbyDepth r) (i+nearbyDepth r+1) E (highRate r) ∧
    ∀ z : GapWorld, GroupSample m b L n z → 10*allowanceD m L M n i z ≤ r →
      allowanceF m L r₀ n i z < r → z ∉ E → groupClaim m b L M n i r₀ r U z

def GroupTests (m b : Path) (L : ℝ) (M n r₀ : ℕ) (R : Measure GapArray) :=
  ∃ U, WindowFamily m R (groupTops L M n) (referenceRange r₀)
    (referenceDepth M) (referenceRate M) U ∧
    ∀ i ∈ groupTops L M n, ∀ r ∈ countThresholds r₀ n, groupTest m b L M n i r₀ r R U

structure GroupSizes (M r₀ : ℕ) : Prop where
  size : 10^16 ≤ M
  logSize : 2000 ≤ Real.log M
  base : 3 ≤ r₀
  level : 10^12 ≤ Real.log r₀
  density : SmallDensityPrice r₀

theorem group_estimate_of_tests {m b : Path} {L : ℝ} {M n P r₀ : ℕ} {R : ℕ → Measure GapSample}
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hv : GapEnvironment m b L P n R)
    (hM : GroupSizes M r₀) (hn : 3 ≤ n) (hr : r₀ ≤ groupLevel n)
    (hg : (groupTops L M n).card * (4:ℝ) ≤ groupBudget L n)
    (hc : (groupCutoff L n:ℝ) ≤ 1000*rho L*Real.log n) (θ : ℝ)
    (h : GroupTests m b L M n r₀ (gapTilt (Measure.infinitePi R) (gapArrayTotal L n) θ)) :
    GroupEstimate m b L θ M n R := by
  have hm := all_scales hp (by linarith)
  obtain ⟨U,hu,ht⟩ := h
  unfold groupTest at ht
  choose! E he hw using ht
  obtain ⟨F,hF,hs⟩ := good_group_sample hv hp hL hn
  obtain ⟨Y,hy,ha⟩ := density_cost hm hM.base hM.density hc
  have hM' : 0 < M := by have := hM.size; omega
  refine group_estimate_of_families (E:=fun p => E p.1 p.2) hm hM.size (hv.shifted_prob hm hL θ)
    (by have := hM.base; omega) hM.level hr hg (removal_group_cost hm hM.size hc)
    hy hu he hF ?_
  filter_upwards [hs] with z hz
  intro hf
  have hz' := hz hf
  refine ⟨fun i => allowanceD m L M n i z,fun i => allowanceF m L r₀ n i z,
    earlyPairs_total hM.size hM.logSize (group_separated hM') hz'.raw,
    (densityDefect_total _ _ _ _ _ _).trans (ha _),fun _ _ => densityDefect_nonneg _ _ _ _ _ _,?_⟩
  intro i hi r hr hd hfr hzr
  exact hw i hi r hr z hz' hd hfr hzr

end KacChapterSeven
