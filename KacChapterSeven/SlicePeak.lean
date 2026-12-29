import KacChapterSeven.NarrowVerified

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 Polynomial

theorem peak_nn {S : Finset ℝ} (h : S.Nonempty) (l : ℝ → ℝ) (L : ℝ) (P : ℝ[X]) (s : ℝ) :
    0 ≤ markPeak S l L P s := by
  obtain ⟨x,hx⟩ := h
  exact le_trans (by unfold peakTerm polyEnvelope; positivity) (peakTerm_le hx)

theorem RateScale.peak_price {r : ℕ} (h : RateScale r) :
    1+2*ratePower r 5000000 ≤ Real.exp (1000*Real.log r) := by
  have he := h.step (by norm_num : (5000000:ℝ)+1 ≤ 10000000)
  rw [show Real.exp (1000*Real.log r) = ratePower r 10000000 by unfold ratePower; norm_num]
  linarith only [he,rate_one r (by norm_num : (0:ℝ) ≤ 5000000)]

variable {P : ℝ[X]} {s W J R σ : ℝ} {d e : ℕ} {p : MarkIndex}
variable {m b : Path} {L : ℝ} {M n k i r₀ r l : ℕ} {z : GapWorld}
  (h : ErrorSetup m b L M n k i r₀ r)

include h

theorem ErrorSetup.site_peak {f : ℝ → MarkIndex} {Y : ℝ} (hy : Y = windowWidth M r L)
    (hz : GroupSample m b L n z) (hs : |σ| = 1)
    (ht : TopSite (m i) (wideSites m i r Y z) f) (hp : p ∈ wideSites m i r Y z)
    (P : ℝ[X]) (s : ℝ) :
    |siteEval (m i) L s P b σ z.2 p| ≤
      2*|b i| * markPeak (wideList m i r Y z) (siteLabel i f) L P s := by
  subst Y
  have hn := h.scale.near (slice_sub (le_refl _) (le_refl _) (h.slice_mem.mp hp).1)
  have hb : |b p.1| ≤ |b i| * Real.exp (L*siteLabel i f (sitePosition (m i) p)) := by
    rw [h.scale.index.amp_ratio hn h.par h.scale.large]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub (Nat.cast_le.mpr (ht.high p hp)) le_rfl) (by linarith [h.big])))
      (abs_nonneg _)
  have hv : sitePosition (m i) p ∈ wideList m i r (windowWidth M r L) z :=
    Finset.mem_image_of_mem _ hp
  rw [siteEval,abs_mul,kernel_abs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (peakTerm_le hv) (by positivity))
  rw [peakTerm,←mul_assoc, mul_assoc 2]
  exact mul_le_mul_of_nonneg_right ((site_term b hz.raw hs p).2.trans
    (mul_le_mul_of_nonneg_left hb (by norm_num))) (by unfold polyEnvelope; positivity)

theorem ErrorSetup.slice_peak {f : ℝ → MarkIndex} {Y : ℝ} (hy : Y = windowWidth M r L)
    (hz : GroupSample m b L n z) (hs : |σ| = 1)
    (ht : TopSite (m i) (wideSites m i r Y z) f) (hb : z.2 ∉ wideBad m i r Y)
    (hn : (wideList m i r Y z).Nonempty) (P : ℝ[X]) (s : ℝ) :
    |sliceEval m b L M i r (nearbyDepth r) (nearbyDepth r) z P σ s| ≤
      ratePower r 5000000 * (2*|b i| * markPeak (wideList m i r Y z) (siteLabel i f) L P s) := by
  have hu : 0 ≤ 2*Y := by rw [hy]; linarith only [h.width.1]
  have hv : ((wideSites m i r Y z).card:ℝ) ≤ ratePower r 5000000 :=
    (Nat.cast_le.mpr (Finset.card_le_card (visible_box (h.positive i) hu))).trans
      (le_of_not_ge (fun he => hb (Or.inr (Or.inr he))))
  have hp := peak_nn hn (siteLabel i f) L P s
  subst Y
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun p hp => h.site_peak rfl hz hs ht hp P s)).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hv (by positivity)

end KacChapterSeven
