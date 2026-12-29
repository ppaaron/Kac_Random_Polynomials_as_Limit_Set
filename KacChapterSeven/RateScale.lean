import KacChapterSeven.MeshCoverage

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def ratePower (r : ℕ) (a : ℝ) := Real.exp (a/10000*Real.log r)

theorem rate_pos (r : ℕ) (a : ℝ) : 0 < ratePower r a := Real.exp_pos _

theorem rate_zero (r : ℕ) : ratePower r 0 = 1 := by simp [ratePower]

theorem rate_mul (r : ℕ) (a b : ℝ) :
    ratePower r a * ratePower r b = ratePower r (a+b) := by
  rw [ratePower,ratePower,ratePower,←Real.exp_add]
  congr 1
  ring

theorem rate_div (r : ℕ) (a b : ℝ) :
    ratePower r a / ratePower r b = ratePower r (a-b) := by
  rw [ratePower,ratePower,ratePower,←Real.exp_sub]
  congr 1
  ring

theorem rate_mono {a b : ℝ} (r : ℕ) (h : a ≤ b) : ratePower r a ≤ ratePower r b :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right h (by norm_num)) (Real.log_natCast_nonneg _))

theorem rate_one {a : ℝ} (r : ℕ) (h : 0 ≤ a) : 1 ≤ ratePower r a :=
  (rate_zero r).symm.le.trans (rate_mono r h)

structure RateScale (r : ℕ) : Prop where
  base : 3 ≤ r
  level : 10000 ≤ Real.log r
  slow : 10^10 * Real.log r ≤ ratePower r 1

theorem rateScale_eventually : ∀ᶠ r in atTop, RateScale r := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/10000)).bound
    (by norm_num : (0:ℝ)<1/10^10)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_ge_atTop 3,
    tendsto_log_natCast_atTop.eventually (eventually_ge_atTop 10000)] with r hr hh hl
  refine ⟨hh,hl,?_⟩
  have hp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg _),
    abs_of_nonneg (by positivity),Real.rpow_def_of_pos hp,mul_comm (Real.log r)] at hr
  unfold ratePower
  linarith only [hr]

variable {r : ℕ}

theorem RateScale.eq (h : RateScale r) : ratePower r 10000 = r := by
  have hp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by have := h.base; omega)
  rw [ratePower,div_self (by norm_num : (10000:ℝ) ≠ 0),one_mul,Real.exp_log hp]

theorem RateScale.pow (h : RateScale r) (k : ℕ) :
    ratePower r (10000*k) = (r:ℝ)^k := by
  conv => rhs; rw [←h.eq]
  unfold ratePower
  rw [←Real.exp_nat_mul]
  congr 1
  ring

theorem RateScale.const (h : RateScale r) {x : ℝ} (hx : x ≤ 10^10) : x ≤ ratePower r 1 := by
  linarith only [hx,h.slow,h.level]

theorem RateScale.step (h : RateScale r) {a b : ℝ} (hab : a+1 ≤ b) :
    10^10*ratePower r a ≤ ratePower r b := by
  refine (mul_le_mul_of_nonneg_right (h.const le_rfl) (rate_pos _ a).le).trans ?_
  rw [rate_mul]
  exact rate_mono r (by linarith)

theorem RateScale.add (h : RateScale r) {x y a b c : ℝ}
    (hx : x ≤ ratePower r a) (hy : y ≤ ratePower r b) (ha : a+1 ≤ c) (hb : b+1 ≤ c) :
    x+y ≤ ratePower r c := by
  linarith only [hx,hy,h.step ha,h.step hb,rate_pos r c]

theorem rate_prod {x y a b c : ℝ} (hx : x ≤ ratePower r a) (hy : y ≤ ratePower r b)
    (hn : 0 ≤ y) (h : a+b ≤ c) : x*y ≤ ratePower r c := by
  refine (mul_le_mul hx hy hn (rate_pos _ _).le).trans ?_
  rw [rate_mul]
  exact rate_mono _ h

end KacChapterSeven
