import KacChapterSeven.Refresh
import Mathlib.Probability.Distributions.Exponential

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def markExp := expMeasure 1

instance markExp_prob : IsProbabilityMeasure markExp :=
  isProbabilityMeasure_expMeasure zero_lt_one

def clocks := iidCoefficientMeasure markExp
instance clocks_prob : IsProbabilityMeasure clocks := by unfold clocks; infer_instance

theorem markExp_tail {t : ℝ} (ht : 0 ≤ t) : markExp.real (Ioi t) = Real.exp (-t) := by
  rw [← compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ,← cdf_eq_real,
    markExp,cdf_expMeasure_eq zero_lt_one,if_pos ht,one_mul,sub_sub_cancel]

theorem markExp_positive : ∀ᵐ x ∂markExp, 0 < x := by
  apply ae_iff.mpr
  rw [show {x : ℝ | ¬0 < x} = Iic 0 by ext x; simp]
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  rw [← cdf_eq_real,markExp,cdf_expMeasure_eq zero_lt_one]
  norm_num

theorem clock_law (i : ℕ) :
    MeasurePreserving (Function.eval i) clocks markExp :=
  measurePreserving_eval_infinitePi (fun _ => markExp) i

theorem clocks_positive : ∀ᵐ z ∂clocks, ∀ i, 0 < z i :=
  ae_all_iff.mpr (fun i => (clock_law i).quasiMeasurePreserving.ae markExp_positive)

theorem clocks_indep : iIndepFun (fun i (z : Path) => z i) clocks := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)]
  have he (i : ℕ) : clocks.map (fun z => z i) = markExp := (clock_law i).map_eq
  simp only [he,Measure.map_id']
  rfl

theorem markExp_integral (f : ℝ → ℝ) :
    (∫ x, f x ∂markExp) = ∫ x : ℝ in Ioi 0, Real.exp (-x)*f x := by
  change (∫ x, f x ∂volume.withDensity (exponentialPDF 1)) = _
  have hm : Measurable (exponentialPDF 1) := by
    simp only [funext (exponentialPDF_eq 1)]
    exact (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) f,← integral_Ici_eq_integral_Ioi,
    ← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [exponentialPDF_eq,smul_eq_mul]
  by_cases hx : 0 ≤ x
  · rw [if_pos hx,Set.indicator_of_mem (show x ∈ Ici (0:ℝ) from hx),one_mul,one_mul,
      ENNReal.toReal_ofReal (by positivity)]
  · rw [if_neg hx,Set.indicator_of_notMem (show x ∉ Ici (0:ℝ) from hx)]
    simp

theorem markExp_laplace (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (∫ x, x^k * Real.exp (-(s*x)) ∂markExp) = (1/(s+1))^(k+1) * k.factorial := by
  rw [markExp_integral]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < (k:ℝ)+1)
    (by positivity : 0 < s+1)
  rw [Real.Gamma_nat_eq_factorial,add_sub_cancel_right,
    show (k:ℝ)+1 = ((k+1:ℕ):ℝ) by simp,Real.rpow_natCast] at h
  apply Eq.trans _ h
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only
    rw [Real.rpow_natCast,←mul_assoc,mul_comm (Real.exp _),mul_assoc,←Real.exp_add]
    congr 2
    ring)

theorem markExp_moment (k : ℕ) : Integrable (fun x => x^k) markExp := by
  by_contra h
  have hh := markExp_laplace k (show (0:ℝ) ≤ 0 from le_rfl)
  simp only [zero_mul,neg_zero,Real.exp_zero,mul_one,integral_undef h,zero_add,div_one,one_pow,
    one_mul] at hh
  exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) hh.symm

end KacChapterSeven
