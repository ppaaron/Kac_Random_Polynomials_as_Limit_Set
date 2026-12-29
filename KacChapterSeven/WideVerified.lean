import KacChapterSeven.PeakMargin

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 Polynomial

theorem poly_zero_sum (w L s : ℝ) (n : ℕ) (x : Path) :
    groupEval w L (polyPath w 0 x) n s = 0 := by
  simp [groupEval,polyPath]

variable {m b : Path} {L : ℝ} {M n k i r₀ r l : ℕ} {z : GapWorld}
  (h : ErrorSetup m b L M n k i r₀ r)

include h

theorem ErrorSetup.wide_verified (hz : GroupSample m b L n z)
    (hf : allowanceF m L r₀ n i z < r) (hl : L ≤ ratePower r 10100)
    (hb : z.2 ∉ wideBad m i r (windowWidth M r L)) :
    WideError m b L M n i r (windowWidth M r L) z := by
  intro f ht σ hσ
  have hm := TopSite.wide h.scale h.par h.size hl rfl ht hb
  have ha := h.size.wide_policy M h.big
  constructor
  · intro P hP hd s hs
    by_cases he : P = 0
    · have hv := peak_nn hm.ne (siteLabel i f) L P s
      subst P
      rw [poly_zero_sum,abs_zero]
      exact mul_nonneg (by positivity) hv
    have hk := wide_kernel hd he hm.pos hm.width hs hm.cutoff
    have hv := h.peak_margin hm hd he hs
    have hu := h.prefix_bound ha hk hs hz hσ
    have hh := h.approx ha hk hz hσ hP hf hu
    exact margin_sum h.size.toRateScale (abs_nonneg _) hk.nn hv hh
      (h.slice_peak rfl hz hσ ht hb hm.ne P s)
  intro P hP hd s hs
  by_cases he : P = 0
  · have hv := peak_nn hm.ne (siteLabel i f) L P s
    subst P
    rw [poly_zero_sum,abs_zero]
    exact mul_nonneg (by positivity) hv
  have hk := wide_kernel hd he hm.pos hm.width hs hm.cutoff
  exact margin_prefix (abs_nonneg _) hk.nn (h.peak_margin hm hd he hs)
    (h.prefix_error ha hk hz hσ hP hf)

end KacChapterSeven
