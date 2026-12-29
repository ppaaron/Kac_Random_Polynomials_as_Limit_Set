import KacChapterSeven.RateScale

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def windowWidth (M : ℕ) (r : ℕ) (L : ℝ) :=
  100000*(3*groupLength M+24)*(Real.log r + r/L)

structure WindowSize (M r : ℕ) : Prop extends RateScale r where
  size : 10^16 ≤ M
  pad : 2*(groupPad M:ℝ)+1 ≤ 0.002*M
  height : 100000*(3*groupLength M+24) ≤ Real.log r
  reference : 1/(r:ℝ)^1000 ≤ refPoint M

theorem window_sizes : ∀ᶠ M : ℕ in atTop, ∀ᶠ r : ℕ in atTop, WindowSize M r := by
  filter_upwards [eventually_ge_atTop (10^16),groupPad_small] with M hM hp
  filter_upwards [rateScale_eventually,refPoint_power M,
    tendsto_log_natCast_atTop.eventually (eventually_ge_atTop (100000*(3*groupLength M+24)))]
    with r hr hc hh
  exact ⟨hr,hM,hp,hh,hc⟩

variable {M r : ℕ} {L : ℝ}

theorem RateScale.r_ge (h : RateScale r) : (3:ℝ) ≤ r := by exact_mod_cast h.base

theorem RateScale.log_le (h : RateScale r) : Real.log r ≤ ratePower r 1 := by
  linarith only [h.level,h.slow]

theorem RateScale.r_big (h : RateScale r) : 10^10*Real.log r ≤ r :=
  h.slow.trans ((rate_mono _ (by norm_num : (1:ℝ) ≤ 10000)).trans_eq h.eq)

theorem RateScale.deep (h : RateScale r) : (nearbyDepth r:ℝ) ≤ 101*Real.log r := by
  unfold nearbyDepth
  linarith only [h.level,Nat.ceil_lt_add_one (show 0 ≤ 100*Real.log r from
    mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))]

theorem WindowSize.M_le (h : WindowSize M r) : (M:ℝ) ≤ Real.log r := by
  have he := Real.add_one_le_exp (4.1*M)
  have hh := h.height
  unfold groupLength at hh
  linarith only [he,hh,Nat.cast_nonneg (α:=ℝ) M]

theorem WindowSize.width (h : WindowSize M r) (hL : 30 ≤ L) :
    100000*(Real.log r + r/L) ≤ windowWidth M r L ∧
    2*windowWidth M r L ≤ (r:ℝ)^2 := by
  have hl : 0 < L := by linarith
  have hr := Real.log_natCast_nonneg r
  have hn : (r:ℝ)/L ≤ r := (div_le_self (by positivity) (by linarith))
  have ha : Real.log r + r/L ≤ 2*(r:ℝ) := by linarith [h.r_big]
  constructor
  · exact mul_le_mul_of_nonneg_right (by
      linarith [show 0 < groupLength M from Real.exp_pos _]) (by positivity)
  unfold windowWidth
  rw [←mul_assoc]
  refine (mul_le_mul (show 2*(100000*(3*groupLength M+24)) ≤ (r:ℝ)/2 by
    linarith only [h.height,h.r_big,hr]) ha (by positivity) (by positivity)).trans_eq ?_
  ring

theorem WindowSize.narrow (h : WindowSize M r) (hL : ratePower r 10100 ≤ L) :
    2*windowWidth M r L ≤ ratePower r 4 := by
  have hh : (r:ℝ) ≤ L := h.eq.symm.le.trans ((rate_mono _ (by norm_num)).trans hL)
  have hl : 0 < L := by linarith [h.r_ge]
  have ha : Real.log r+r/L ≤ ratePower r 2 :=
    h.add h.log_le (by exact (div_le_one_of_le₀ hh hl.le).trans (rate_one r (le_refl 0)))
      (by norm_num) (by norm_num)
  unfold windowWidth
  exact rate_prod (h.const (by norm_num)) (rate_prod (h.height.trans h.log_le) ha
    (add_nonneg (Real.log_natCast_nonneg _) (by positivity)) (by norm_num : (1:ℝ)+2 ≤ 3))
    (by have := Real.log_natCast_nonneg r; unfold groupLength; positivity) (by norm_num)

end KacChapterSeven
