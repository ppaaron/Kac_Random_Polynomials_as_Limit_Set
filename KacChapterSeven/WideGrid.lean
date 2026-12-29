import KacChapterSeven.NarrowConclusion

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def rateCeil (r : ℕ) (a : ℝ) := ⌈ratePower r a⌉₊

def rateSteps (M r : ℕ) := ⌈groupLength M / ratePower r (-200)⌉₊

variable {M r : ℕ} {L Y : ℝ}

theorem RateScale.ceil (h : RateScale r) {a : ℝ} (ha : 0 ≤ a) :
    (rateCeil r a:ℝ) ≤ ratePower r (a+1) := by
  unfold rateCeil
  linarith only [h.step (le_refl (a+1)),rate_one r ha,
    Nat.ceil_lt_add_one (rate_pos r a).le]

theorem rate_ceil_le (r : ℕ) (a : ℝ) : ratePower r a ≤ (rateCeil r a:ℝ) := Nat.le_ceil _

theorem WindowSize.grid_scale (h : WindowSize M r) :
    SecantGrid (groupLength M) (3*groupLength M) (ratePower r (-200)) (rateSteps M r) ∧
    (rateSteps M r:ℝ) ≤ ratePower r 202 := by
  have hd := rate_pos r (-200)
  have hg : 1 ≤ groupLength M := Real.one_le_exp_iff.mpr (by positivity)
  have ht := h.step (by norm_num : (-200:ℝ)+1 ≤ 0)
  rw [rate_zero] at ht
  have hs : ratePower r (-200) ≤ 1/10 := by linarith only [ht]
  have hu := Nat.ceil_lt_add_one (div_nonneg (zero_le_one.trans hg) hd.le)
  have hh : groupLength M ≤ ratePower r 1 := by linarith only [h.height,h.log_le,hg]
  constructor
  · refine ⟨hd,hs,(div_le_iff₀ hd).mp (Nat.le_ceil _),?_⟩
    have hv := mul_le_mul_of_nonneg_right hu.le hd.le
    rw [add_mul,div_mul_cancel₀ _ hd.ne',one_mul] at hv
    unfold rateSteps
    linarith only [hv,hg,hs]
  refine hu.le.trans (h.add ?_ (rate_zero _).symm.le
    (by norm_num : (1:ℝ) - -200 +1 ≤ 202) (by norm_num))
  rw [←rate_div]
  exact div_le_div_of_nonneg_right hh hd.le

theorem WindowSize.resolution (h : WindowSize M r) :
    32*Real.exp (3*groupLength M) ≤ r := by
  refine (mul_le_mul_of_nonneg_right (show 32 ≤ Real.exp 32 by
    linarith only [Real.add_one_le_exp 32]) (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,←Real.le_log_iff_exp_le (by linarith [h.r_ge])]
  linarith only [h.height,show 0 < groupLength M from Real.exp_pos _]

theorem WindowSize.cutoff (M r : ℕ) (hl : 0 < L) :
    (3*groupLength M+24)*r ≤ L*windowWidth M r L / 12 := by
  have hg : 0 < 3*groupLength M+24 := by unfold groupLength; positivity
  have hh := Real.log_natCast_nonneg r
  have ht : (r:ℝ) ≤ L*(Real.log r+r/L) := by
    rw [mul_add,mul_div_cancel₀ _ hl.ne']
    exact le_add_of_nonneg_left (by positivity)
  unfold windowWidth
  linarith only [mul_le_mul_of_nonneg_left ht hg.le,
    mul_nonneg hg.le (Nat.cast_nonneg (α:=ℝ) r)]

theorem RateScale.peak_loss (h : RateScale r) (hy : 0 ≤ Y) (hu : 2*Y ≤ (r:ℝ)^2) :
    Real.log (1+2*Y) ≤ ratePower r 1 ∧ peakPenalty r Y ≤ ratePower r 1 := by
  have hh := h.add (rate_zero _).symm.le (hu.trans_eq (h.pow 2).symm)
    (by norm_num : (0:ℝ)+1 ≤ 20001) (by norm_num)
  have ht := Real.log_le_log (by positivity) hh
  rw [ratePower,Real.log_exp] at ht
  have hr : (0:ℝ) < r := by linarith [h.r_ge]
  rw [peakPenalty,peakCost,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_ofNat]
  constructor <;> linarith only [ht,h.level,h.slow,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

end KacChapterSeven
