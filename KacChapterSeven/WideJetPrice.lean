import KacChapterSeven.WideDegree

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

variable {M r : ℕ} {L Y : ℝ}

theorem RateScale.jet_depth (h : RateScale r) :
    (2*(rateCeil r 400:ℝ)+1)*ratePower r 8500 + 4 ≤ ratePower r 9750/2 := by
  have hh : 2*(rateCeil r 400:ℝ)+1 ≤ ratePower r 402 := by
    linarith only [h.ceil (by norm_num : (0:ℝ) ≤ 400),
      h.step (by norm_num : (400:ℝ)+1+1 ≤ 402),rate_one r (by norm_num : (0:ℝ) ≤ 400+1)]
  have he := rate_prod hh (le_refl (ratePower r 8500)) (rate_pos _ _).le
    (by norm_num : (402:ℝ)+8500 ≤ 9000)
  linarith only [he,h.step (by norm_num : (9000:ℝ)+1 ≤ 9750),rate_one r (by norm_num : (0:ℝ) ≤ 9000)]

theorem RateScale.jet_loss (h : RateScale r) (hy : 0 ≤ Y) (hu : 2*Y ≤ (r:ℝ)^2) :
    (rateCeil r 400:ℝ)*Real.log (1+2*Y) ≤ ratePower r 410 :=
  rate_prod (h.ceil (by norm_num)) (h.peak_loss hy hu).1
    (Real.log_nonneg (by linarith)) (by norm_num)

theorem RateScale.trunc_loss (h : RateScale r) (hy : 0 ≤ Y) (hu : 2*Y ≤ (r:ℝ)^2) :
    -(r:ℝ)+(rateCeil r 400:ℝ)*Real.log (1+2*Y) ≤ -ratePower r 9750 := by
  linarith only [h.jet_loss hy hu,h.eq,h.step (by norm_num : (410:ℝ)+1 ≤ 10000),
    h.step (by norm_num : (9750:ℝ)+1 ≤ 10000),h.r_ge]

theorem WindowSize.jet_price (h : WindowSize M r) :
    (rateSteps M r:ℝ)*(2*Real.exp (-((rateCeil r 400:ℝ)*ratePower r 9750/2))) ≤
      (highRate r)^2 := by
  have hu := mul_le_mul_of_nonneg_right (rate_ceil_le r 400) (rate_pos r 9750).le
  rw [rate_mul] at hu
  have hc := rate_prod h.grid_scale.2 (h.const (by norm_num : (2:ℝ) ≤ 10^10))
    (by norm_num) (by norm_num : (202:ℝ)+1 ≤ 10000000)
  have hh := h.consume hc (rate_mono r (by norm_num : (10001:ℝ) ≤ 400+9750))
  rw [←mul_assoc]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (by positivity : 0 ≤ (rateSteps M r:ℝ)*2)).trans (hh.trans ?_)
  · have ht := rate_pos r (400+9750)
    rw [neg_div]
    exact neg_le_neg (div_le_div₀ (ht.le.trans hu) hu (by norm_num) (by norm_num))
  linarith only [h.budget,show 0 < flagPrice r from Real.exp_pos _]

theorem WindowSize.jet_cost (h : WindowSize M r) (hy : 0 ≤ Y) (hu : 2*Y ≤ (r:ℝ)^2) :
    (rateSteps M r:ℝ)*testBudget (1000*Real.log r) (ratePower r 9750) Y (rateCeil r 400)
      ≤ ratePower r 9999 := by
  rw [mul_comm]
  refine rate_prod (a:=9760) ?_ h.grid_scale.2 (by positivity) (by norm_num)
  have hv : Real.log 2 ≤ ratePower r 1 :=
    h.const (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have hh := rate_prod (h.ceil (by norm_num : (0:ℝ) ≤ 400)) hv
    (Real.log_nonneg (by norm_num)) (by norm_num : (400:ℝ)+1+1 ≤ 410)
  unfold testBudget
  linarith only [h.jet_loss hy hu,h.slow,hh,h.step (by norm_num : (410:ℝ)+1 ≤ 9760),
    h.step (by norm_num : (1:ℝ)+1 ≤ 9760),h.step (by norm_num : (9750:ℝ)+1 ≤ 9760),
    rate_pos r 9760]

end KacChapterSeven
