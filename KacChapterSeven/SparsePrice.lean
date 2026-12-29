import KacChapterSeven.ThinPrice

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem siteIntensity_nn {m : Path} (hm : ∀ i, 2 ≤ m i)
    {w : ℝ} (hw : 0 ≤ w) (I : Finset ℕ) : 0 ≤ siteIntensity m w I :=
  Finset.sum_nonneg (fun i _ => div_nonneg hw (by linarith [hm i]))

variable {M n i k r : ℕ} {L X : ℝ} {m b : Path}

theorem RateScale.inv (h : RateScale r) (k : ℕ) :
    1/(r:ℝ)^k = ratePower r (-(10000*k)) := by
  rw [←h.pow,←rate_zero r,rate_div,zero_sub]

theorem GroupScale.sparse_price (g : GroupScale L n i k r) (hp : InwardParameters L m b)
    (h : RateScale r) (hx : 0 ≤ X) (hX : X ≤ ratePower r 4) :
    (tableLaw m).real (sparseFailure (m i) X (ratePower r (-50))
      (testLayers i r (thinDepth r)) r) ≤ flagPrice r := by
  let I := testLayers i r (thinDepth r)
  have hm := all_scales hp (by linarith [g.large])
  have hw : 0 < m i := by linarith [hm i]
  have ht := Real.log_natCast_nonneg r
  have hu : 1/m i ≤ ratePower r (-50) := by
    have hr : (0:ℝ) < r := by linarith [h.r_ge]
    refine (one_div_le_one_div_of_le (by positivity) (g.powers hp).1).trans ?_
    rw [h.inv]
    exact rate_mono _ (by norm_num)
  have hd := rate_pos r (-50)
  have hv : 3*ratePower r (-50) + 1/m i ≤ ratePower r (-49) := by
    linarith only [h.step (by norm_num : (-50:ℝ)+1 ≤ -49),hu,hd]
  have hb : I.card*(3*ratePower r (-50)+1/m i)*siteIntensity m (m i) I *
      Real.exp (0.001*Real.log r) ≤ ratePower r 9999 := by
    rw [show Real.exp (0.001*Real.log r) = ratePower r 10 by unfold ratePower; norm_num]
    exact rate_prod (rate_prod (rate_prod (h.layer_card h.thin i) hv (by positivity)
      (by norm_num : (1:ℝ)+ -49 ≤ -48)) (g.thin_intensity hp h)
      (siteIntensity_nn hm hw.le I) (by norm_num : (-48:ℝ)+10016 ≤ 9968))
        le_rfl (rate_pos _ _).le (by norm_num)
  refine (sparse_tail hm hw hd (by positivity : 0 ≤ 0.001*Real.log r) r).trans ?_
  rw [flagPrice,Real.exp_le_exp]
  have hc := h.cells (b:= -50) hx hX (by norm_num : (4:ℝ)- -50+1 ≤ 9999) (by norm_num)
  have he := h.step (by norm_num : (9999:ℝ)+1 ≤ 10000)
  rw [h.eq] at he
  unfold I at hb
  linarith only [he,hb,hc,mul_le_mul_of_nonneg_left h.level
    (Nat.cast_nonneg (α:=ℝ) r),h.r_ge]

end KacChapterSeven
