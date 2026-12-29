import KacChapterSeven.SiteSupport

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

variable {M n k r i d u : ℕ} {L X δ H : ℝ}

theorem WindowSize.base_count (h : WindowSize M r) (hd : 10*d ≤ r) (hu : u ≤ nearbyDepth r) :
    baseBound M (groupPad M) d u 0 ≤ r := by
  have ha : 5*(d:ℝ) ≤ (r:ℝ)/2 := by
    have ht := Nat.cast_le (α:=ℝ) |>.mpr hd
    push_cast at ht
    linarith
  refine Nat.cast_le (α:=ℝ) |>.mp ?_
  unfold baseBound
  push_cast
  linarith only [h.pad,h.M_le,ha,h.deep,Nat.cast_le (α:=ℝ) |>.mpr hu,h.r_big,h.level]

theorem WindowSize.pad_le (h : WindowSize M r) : groupPad M ≤ nearbyDepth r := by
  refine Nat.cast_le (α:=ℝ) |>.mp ?_
  unfold nearbyDepth
  linarith only [h.pad,h.M_le,h.level,Nat.le_ceil (100*Real.log r)]

theorem WindowSize.wide (h : WindowSize M r) (hl : 30 ≤ L) : 1 ≤ windowWidth M r L := by
  have hp : 0 < L := by linarith
  linarith only [h.level,(h.width hl).1,show 0 ≤ (r:ℝ)/L by positivity]

structure NarrowSpacing (r : ℕ) (L δ H : ℝ) : Prop where
  positive : 0 < δ
  small : δ ≤ 1
  lower : ratePower r 10001 ≤ H
  upper : H ≤ L*δ/100

theorem thin_spacing (h : RateScale r) (hl : ratePower r 10100 ≤ L) :
    NarrowSpacing r L (ratePower r (-50)) (ratePower r 10040) := by
  refine ⟨rate_pos _ _,(rate_mono _ (by norm_num : (-50:ℝ) ≤ 0)).trans_eq (rate_zero _),
    rate_mono _ (by norm_num),?_⟩
  have hv := mul_le_mul_of_nonneg_right hl (rate_pos r (-50)).le
  rw [rate_mul] at hv
  linarith only [hv,h.step (by norm_num : (10040:ℝ)+1 ≤ 10100 + -50),rate_pos r 10040]

theorem base_spacing (r : ℕ) : ∀ᶠ L in atTop, ratePower r 10100 ≤ L ∧
    NarrowSpacing r L (Real.exp (-ratePower r 5000000)) (ratePower r 5000000) := by
  let H := ratePower r 5000000
  filter_upwards [eventually_ge_atTop (ratePower r 10100),
    eventually_ge_atTop (100*H/Real.exp (-H))] with L hl hh
  exact ⟨hl,Real.exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (rate_pos _ _).le),
    rate_mono _ (by norm_num),by linarith only [(div_le_iff₀ (Real.exp_pos _)).mp hh]⟩

theorem NarrowSpacing.cost {s : ℕ} (hh : NarrowSpacing r L δ H)
    (h : RateScale r) (hx : 0 ≤ X) (hu : X ≤ ratePower r 4) (hs : s ≤ r) :
    (1+X)^s ≤ Real.exp (L*δ/100) := by
  have ht := h.add (rate_zero _).symm.le hu (by norm_num : (0:ℝ)+1 ≤ 5) (by norm_num)
  have hv := Real.log_le_log (by positivity) ht
  rw [ratePower,Real.log_exp] at hv
  rw [←Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_pow,Real.log_exp]
  have he := mul_le_mul (Nat.cast_le (α:=ℝ) |>.mpr hs) hv
    (Real.log_nonneg (by linarith)) (Nat.cast_nonneg _)
  linarith only [he,h.toll,hh.upper,hh.lower,rate_pos r 10001]

end KacChapterSeven
