import KacChapterSeven.WideJetPrice

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

variable {M r : ℕ} {L : ℝ}

theorem WindowSize.wide_cost (h : WindowSize M r) (hL : 30 ≤ L) (hl : L ≤ ratePower r 10100) :
    50*L*windowWidth M r L*ratePower r (-200) ≤ ratePower r 9999 := by
  have hp : 0 < L := by linarith
  let C := 100000*(3*groupLength M+24)
  have ht : L*Real.log r+r ≤ ratePower r 10102 :=
    h.add (rate_prod hl h.log_le (Real.log_natCast_nonneg _)
      (by norm_num : (10100:ℝ)+1 ≤ 10101)) h.eq.symm.le (by norm_num) (by norm_num)
  have hv : 0 < C := by unfold C groupLength; positivity
  rw [show 50*L*windowWidth M r L = 50*C*(L*Real.log r + r) by
    change 50*L*(C*(Real.log r+r/L)) = _
    field_simp]
  have he := Real.log_natCast_nonneg r
  exact rate_prod (rate_prod (rate_prod (h.const (by norm_num)) (h.height.trans h.log_le)
    hv.le (by norm_num : (1:ℝ)+1 ≤ 2)) ht (by positivity) (by norm_num : (2:ℝ)+10102 ≤ 10104))
    le_rfl (rate_pos _ _).le (by norm_num)

theorem WindowSize.wide_budget (h : WindowSize M r) (hL : 30 ≤ L) (hl : L ≤ ratePower r 10100) :
    (rateSteps M r:ℝ)*testBudget (1000*Real.log r) (ratePower r 9750)
      (windowWidth M r L) (rateCeil r 400) +
      50*L*windowWidth M r L*ratePower r (-200) < (↑(r/2:ℕ):ℝ)*Real.log 2 := by
  have hy := h.wide hL
  have hv := h.jet_cost (by linarith) (h.width hL).2
  have hc : r ≤ 2*(r/2)+1 := by omega
  have ht := Nat.cast_le (α:=ℝ) |>.mpr hc
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at ht
  have hh := mul_le_mul_of_nonneg_left (Real.log_two_gt_d9.le)
    (Nat.cast_nonneg (α:=ℝ) (r/2))
  linarith only [ht,hh,hv,h.wide_cost hL hl,h.r_ge,h.eq,h.step (by norm_num : (9999:ℝ)+1 ≤ 10000)]

theorem RateScale.packing (h : RateScale r) {S : Finset ℝ}
    (hs : SeparatedCost S (ratePower r (-10000000)) (ratePower r 10100)) :
    LocalPacking S (Real.exp (-ratePower r 8500)) (rateCeil r 1700) := by
  have hh := rate_pos r 8500
  apply hs.packing (R:=ratePower r 8500/2) _ (by positivity)
  · have hv := mul_le_mul_of_nonneg_right (rate_ceil_le r 1700) hh.le
    rw [rate_mul] at hv
    linarith only [hv,h.step (by norm_num : (10100:ℝ)+1 ≤ 1700+8500),rate_pos r 10100]
  have hv := (h.slow.trans (rate_mono _ (by norm_num : (1:ℝ) ≤ 8500)))
  rw [←Real.exp_add,show ratePower r (-10000000) = Real.exp (-10000000/10000*Real.log r) from rfl,Real.exp_le_exp]
  linarith only [hv,h.level]

end KacChapterSeven
