import KacChapterSeven.SwitchEstimate

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def markCoin : Measure ℝ :=
  ENNReal.ofReal (1/2) • Measure.dirac 1 + ENNReal.ofReal (1/2) • Measure.dirac (-1)

instance markCoin_prob : IsProbabilityMeasure markCoin := by
  constructor
  simp only [markCoin,Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [←ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem markCoin_integral (f : ℝ → ℝ) :
    (∫ y, f y ∂markCoin) = (f 1 + f (-1))/2 := by
  have hi (x : ℝ) : Integrable f (ENNReal.ofReal (1/2) • Measure.dirac x) :=
    (integrable_dirac (f:=f) (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  rw [markCoin,integral_add_measure (hi _) (hi _)]
  simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal
    (by norm_num : (0:ℝ) ≤ 1/2),smul_eq_mul]
  ring

theorem coin_abs : ∀ᵐ x ∂markCoin, |x|=1 := by
  rw [ae_iff,markCoin,Measure.add_apply,Measure.smul_apply,Measure.smul_apply]
  have hh : MeasurableSet {x : ℝ | ¬|x| = 1} :=
    (measurableSet_eq_fun measurable_id.abs measurable_const).compl
  rw [Measure.dirac_apply' _ hh,Measure.dirac_apply' _ hh]
  simp

def coins := iidCoefficientMeasure markCoin
instance coins_prob : IsProbabilityMeasure coins := by unfold coins; infer_instance

theorem coin_law (i : ℕ) : MeasurePreserving (Function.eval i) coins markCoin :=
  measurePreserving_eval_infinitePi (fun _ => markCoin) i

theorem all_coin_abs : ∀ᵐ x ∂coins, ∀ i, |x i| = 1 :=
  ae_all_iff.mpr (fun i => (coin_law i).quasiMeasurePreserving.ae coin_abs)

theorem opposite_coins {i j : ℕ} (hij : i ≠ j) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    coins.real {u | (a*u i)*(b*u j) < 0} = 1/2 := by
  let E := {u : Path | (a*u i)*(b*u j) < 0}
  have hm : MeasurableSet E := measurableSet_lt (by fun_prop) measurable_const
  let f := E.indicator (fun _ => (1:ℝ))
  have hi : Integrable f coins := (integrable_const _).indicator hm
  have hh : coins.real E = ∫ x, f x ∂coins := by
    rw [show f = E.indicator (fun _ => (1:ℝ)) from rfl,integral_indicator_const _ hm,
      smul_eq_mul,mul_one]
  change coins.real E = _
  rw [hh]
  apply (refresh_integral i (ν:=markCoin) hi).trans
  apply Eq.trans _ (integral_const (μ:=coins) (1/2:ℝ) |>.trans (by simp))
  apply integral_congr_ae
  filter_upwards [all_coin_abs] with x hx
  have ht : x j ≠ 0 := abs_pos.mp (by rw [hx j]; norm_num)
  have hne := mul_ne_zero ha (mul_ne_zero hb ht)
  rw [markCoin_integral]
  simp only [f,E,Set.indicator,mem_setOf_eq,Function.update_self,
    Function.update_of_ne hij.symm,mul_one,mul_neg_one,neg_mul,neg_lt_zero]
  rcases lt_or_gt_of_ne hne with h|h
  · simp [h,h.not_gt]
  · simp [h,h.not_gt]

end KacChapterSeven
