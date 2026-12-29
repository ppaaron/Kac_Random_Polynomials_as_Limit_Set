import KacChapterSeven.RateDepth

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def flagPrice (r : ℕ) := Real.exp (-0.0001*r*Real.log r)

variable {r : ℕ} {H C : ℝ}

theorem RateScale.budget (h : RateScale r) : 10*flagPrice r ≤ (highRate r)^2 := by
  have hb : 10 ≤ Real.exp 10 := by linarith [Real.add_one_le_exp 10]
  unfold flagPrice highRate
  refine (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,←Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left h.level (Nat.cast_nonneg (α:=ℝ) r),h.r_ge,h.r_big,h.level]

theorem RateScale.toll (h : RateScale r) :
    10^10 * ((r:ℝ)*Real.log r) ≤ ratePower r 10001 := by
  rw [mul_left_comm]
  exact rate_prod h.eq.symm.le h.slow (by have := Real.log_natCast_nonneg r; positivity) (by norm_num)

theorem RateScale.consume (h : RateScale r) (hc : C ≤ ratePower r 10000000)
    (hh : ratePower r 10001 ≤ H) :
    C*Real.exp (-H/8) ≤ flagPrice r := by
  refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans ?_
  rw [ratePower,←Real.exp_add,flagPrice,Real.exp_le_exp]
  have ht := mul_le_mul_of_nonneg_right h.r_ge (Real.log_natCast_nonneg r)
  linarith only [ht,hh,h.toll,Real.log_natCast_nonneg r]

theorem RateScale.pay (h : RateScale r) (hh : ratePower r 10001 ≤ H) :
    Real.exp (-H/4) ≤ flagPrice r := by
  have he := h.consume (rate_one r (by norm_num : (0:ℝ) ≤ 10000000)) hh
  rw [one_mul] at he
  exact le_trans (Real.exp_le_exp.mpr (by linarith only [hh,rate_pos r 10001])) he

theorem RateScale.two (h : RateScale r) : Real.exp (-((r:ℝ)^2)) ≤ flagPrice r := by
  have hu : ratePower r 10001 ≤ (r:ℝ)^2 :=
    (rate_mono r (by norm_num : (10001:ℝ) ≤ 10000*(2:ℕ))).trans_eq (h.pow 2)
  exact le_trans (Real.exp_le_exp.mpr (by linarith [sq_nonneg (r:ℝ)])) (h.pay hu)

theorem RateScale.twin (h : RateScale r) (hl : ratePower r 10001 ≤ C)
    (hc : C ≤ ratePower r 10000000) (hh : ratePower r 10001 ≤ H) :
    C/8 * Real.exp (-H/4) + Real.exp (-C/2) ≤ 2*flagPrice r := by
  rw [two_mul]
  have hc' := (rate_pos _ _).trans_le hl
  have hh' := (rate_pos _ _).trans_le hh
  exact add_le_add ((mul_le_mul (show C/8 ≤ C by linarith)
    (Real.exp_le_exp.mpr (show -H/4 ≤ -H/8 by linarith)) (Real.exp_pos _).le hc'.le).trans
      (h.consume hc hh)) ((Real.exp_le_exp.mpr (by linarith)).trans (h.pay hl))

end KacChapterSeven
