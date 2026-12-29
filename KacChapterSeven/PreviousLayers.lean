import KacChapterSeven.SharedSimulation
import KacChapterSeven.OutwardDrift

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def prior (k : ℕ) := (rawOutward univ)⁻¹ • ∑ i ∈ Finset.range k, outwardLayer i
def priorMass (k : ℕ) := (prior k).real univ
def priorLaw (k : ℕ) := ENNReal.ofReal (priorMass k)⁻¹ • prior k

def rateConstant := 2*normalizer/alpha
def layerClock (k : ℕ) := rateConstant / scale k

theorem rateConstant_pos : 0 < rateConstant :=
  div_pos (mul_pos (by norm_num) normalizer_pos) alpha_pos

theorem layerClock_pos (k : ℕ) : 0 < layerClock k :=
  div_pos rateConstant_pos (zero_lt_one.trans_le (scale_one_le k))

theorem prior_dominated (k : ℕ) : prior k ≤ outwardY := by
  intro S
  rw [prior,outwardY,rawOutward,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    Measure.finset_sum_apply,Measure.sum_apply_of_countable _ S]
  exact mul_le_mul_right (ENNReal.summable.sum_le_tsum _ (fun _ _ => bot_le)) _

instance prior_finite (k : ℕ) : IsFiniteMeasure (prior k) := by
  letI := outwardY_probability
  exact isFiniteMeasure_of_le _ (prior_dominated k)

theorem prior_succ (k : ℕ) :
    prior (k+1) = prior k + (rawOutward univ)⁻¹ • outwardLayer k := by
  rw [prior,Finset.sum_range_succ,smul_add,prior]

theorem markPart_layer (k : ℕ) :
    markPart (layerClock k) (scale k) =
      (rawOutward univ)⁻¹ • ENNReal.ofReal (scale k)⁻¹ • symmetricPart (scale k) := by
  have ha := alpha_pos
  have he : layerClock k*alpha/2 = normalizer*(scale k)⁻¹ := by
    unfold layerClock rateConstant
    have hs := zero_lt_one.trans_le (scale_one_le k)
    field_simp
  rw [markPart,he,ENNReal.ofReal_mul normalizer_pos.le,normalizer,
    ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr raw_mass_pos.ne'),mul_smul]

theorem prior_plus_mark (k : ℕ) : prior k + markPart (layerClock k) (scale k) ≤ outwardY := by
  apply le_trans _ (prior_dominated (k+1))
  rw [prior_succ,markPart_layer,outwardLayer,smul_add,smul_add]
  exact add_le_add le_rfl (Measure.le_add_right le_rfl)

theorem prior_prob {k : ℕ} (h : 0 < priorMass k) : IsProbabilityMeasure (priorLaw k) := by
  constructor
  rw [priorLaw,Measure.smul_apply,smul_eq_mul,ENNReal.ofReal_inv_of_pos h,priorMass,measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.inv_mul_cancel _ (measure_ne_top _ _)]
  exact fun hh => h.ne' (by rw [priorMass,measureReal_def,hh,ENNReal.toReal_zero])

theorem priorLaw_eq {k : ℕ} (h : 0 < priorMass k) :
    ENNReal.ofReal (priorMass k) • priorLaw k = prior k := by
  rw [priorLaw,smul_smul,←ENNReal.ofReal_mul h.le,mul_inv_cancel₀ h.ne',ENNReal.ofReal_one,one_smul]

theorem priorMass_le (k : ℕ) : priorMass k ≤ 1 := by
  letI := outwardY_probability
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (prior_dominated k univ)).trans
    probReal_univ.le

end KacChapterSeven
