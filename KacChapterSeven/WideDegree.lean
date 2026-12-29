import KacChapterSeven.WideGrid

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

variable {M r : ℕ} {L Y : ℝ}

theorem RateScale.jets (h : RateScale r) :
    ((↑(rateCeil r 400*rateCeil r 1700):ℝ)) ≤ ratePower r 2110 := by
  rw [Nat.cast_mul]
  exact rate_prod (h.ceil (by norm_num)) (h.ceil (by norm_num)) (by positivity) (by norm_num)

theorem RateScale.degree_cost (h : RateScale r) :
    r/10 + rateCeil r 2200*(rateCeil r 400*rateCeil r 1700) + rateCeil r 400 + r/2 ≤ r := by
  have ha := rate_prod (h.ceil (by norm_num : (0:ℝ) ≤ 2200)) h.jets (Nat.cast_nonneg _)
    (by norm_num : (2200:ℝ)+1+2110 ≤ 4400)
  have hb := h.add ha (h.ceil (by norm_num : (0:ℝ) ≤ 400))
    (by norm_num : (4400:ℝ)+1 ≤ 9999) (by norm_num)
  have he := h.step (by norm_num : (9999:ℝ)+1 ≤ 10000)
  rw [h.eq] at he
  have hu : 10*(rateCeil r 2200*(rateCeil r 400*rateCeil r 1700)+rateCeil r 400) ≤ r := by
    refine Nat.cast_le (α:=ℝ) |>.mp ?_
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul]
    linarith only [hb,he,h.r_ge]
  omega

theorem WindowSize.peak_cost (h : WindowSize M r) (hy : 0 ≤ Y)
    (hu : 2*Y ≤ (r:ℝ)^2) :
    (rateSteps M r:ℝ)*((↑(rateCeil r 400*rateCeil r 1700):ℝ)*peakPenalty r Y) ≤
      ratePower r 8500/2 := by
  have hv := (h.peak_loss hy hu).2
  rw [←mul_assoc]
  have hb := rate_prod h.grid_scale.2 h.jets (Nat.cast_nonneg _)
    (by norm_num : (202:ℝ)+2110 ≤ 2400)
  rw [mul_comm _ (peakPenalty r Y)]
  have he := rate_prod hv hb (by positivity) (by norm_num : (1:ℝ)+2400 ≤ 2500)
  linarith only [he,h.step (by norm_num : (2500:ℝ)+1 ≤ 8500),rate_pos r 8500]

theorem WindowSize.descent (h : WindowSize M r) (hL : 0 < L) (hl : L ≤ ratePower r 10100) :
    (rateSteps M r:ℝ)*(L*nearbyDepth r-(L*(-(gridDepth r:ℝ))-1)) <
      (rateCeil r 2200:ℝ)*(ratePower r 8500/2) := by
  have hh : (nearbyDepth r:ℝ)+gridDepth r ≤ ratePower r 1 := by
    linarith only [h.deep,Nat.cast_le (α:=ℝ) |>.mpr h.grid,h.slow,h.level]
  have he := h.add (rate_prod hl hh (by positivity) (by norm_num : (10100:ℝ)+1 ≤ 10101))
    (rate_zero _).symm.le (by norm_num : (10101:ℝ)+1 ≤ 10102) (by norm_num)
  have ht := rate_prod h.grid_scale.2 he (by positivity) (by norm_num : (202:ℝ)+10102 ≤ 10400)
  have hu := mul_le_mul_of_nonneg_right (rate_ceil_le r 2200) (rate_pos r 8500).le
  rw [rate_mul] at hu
  linarith only [ht,hu,h.step (by norm_num : (10400:ℝ)+1 ≤ 2200+8500),rate_pos r (2200+8500)]

end KacChapterSeven
