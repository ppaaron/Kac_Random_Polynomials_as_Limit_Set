import KacChapterSeven.LogKernel

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def tent (v x : ℝ) := max (v - |x|) 0

theorem tent_integral {v : ℝ} (hv : 0 ≤ v) : (∫ x, tent v x) = v^2 := by
  let f := (Ioc (-v) 0).indicator (fun x => v+x)
  let g := (Ioc 0 v).indicator (fun x => v-x)
  have he : tent v = fun x => f x + g x := by
    funext x
    unfold tent f g
    simp only [indicator, mem_Ioc]
    split_ifs <;> rw [abs_eq_max_neg] <;> grind
  have hf : Integrable f := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
    exact ((show Continuous (fun x : ℝ => v+x) by fun_prop).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hg : Integrable g := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
    exact ((show Continuous (fun x : ℝ => v-x) by fun_prop).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [he, integral_add hf hg, integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (neg_nonpos.mpr hv), ← intervalIntegral.integral_of_le hv,
    intervalIntegral.integral_add intervalIntegrable_const ((show Continuous (fun x : ℝ => x) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_sub intervalIntegrable_const ((show Continuous (fun x : ℝ => x) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const, integral_id, integral_id,
    smul_eq_mul, smul_eq_mul]
  ring

theorem log_add_exp (y : ℝ) :
    Real.log (1+Real.exp y) = max y 0 + soft y := by
  rcases le_total 0 y with h|h
  · rw [soft,abs_of_nonneg h,max_eq_left h,
      show 1+Real.exp y = Real.exp y * (1+Real.exp (-y)) by
        rw [mul_add,mul_one,← Real.exp_add,add_neg_cancel,Real.exp_zero,add_comm],
      Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  · rw [soft,abs_of_nonpos h,neg_neg,max_eq_right h,zero_add]

theorem kernel_factor (v x : ℝ) :
    1 + Real.cosh v * (Real.cosh x)⁻¹ =
      (1+Real.exp (x+v))*(1+Real.exp (x-v))/(1+Real.exp (2*x)) := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_add, Real.exp_sub, two_mul, Real.exp_add,
    Real.exp_neg,Real.exp_neg]
  have hx := Real.exp_pos x
  have hv := Real.exp_pos v
  field_simp
  ring

theorem kernel_split {v : ℝ} (hv : 0 ≤ v) (x : ℝ) :
    Real.log (1+Real.cosh v * (Real.cosh x)⁻¹) =
      tent v x + soft (x+v) + soft (x-v) - soft (2*x) := by
  rw [kernel_factor, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), log_add_exp, log_add_exp, log_add_exp]
  have he : max (x+v) 0 + max (x-v) 0 - max (2*x) 0 = tent v x := by
    unfold tent
    rw [abs_eq_max_neg]
    grind
  linarith

theorem kernel_integral {v : ℝ} (hv : 0 < v) :
    (∫ x, Real.log (1+Real.cosh v * (Real.cosh x)⁻¹)) = v^2 + π^2/4 := by
  have hi : Integrable soft := Integrable.of_integral_ne_zero (by rw [soft_integral];positivity)
  have hj : Integrable (fun x => soft (2*x)) :=
    Integrable.of_integral_ne_zero (by rw [Measure.integral_comp_mul_left, smul_eq_mul, soft_integral]; positivity)
  have ht : Integrable (tent v) :=
    Integrable.of_integral_ne_zero (by rw [tent_integral hv.le];positivity)
  simp_rw [kernel_split hv.le]
  rw [integral_sub (f := fun x => tent v x + soft (x+v) + soft (x-v)) ((ht.add (hi.comp_add_right v)).add (hi.comp_sub_right v)) hj,
    integral_add (f := fun x => tent v x + soft (x+v)) (ht.add (hi.comp_add_right v)) (hi.comp_sub_right v),
    integral_add ht (hi.comp_add_right v), tent_integral hv.le,
    integral_add_right_eq_self, integral_sub_right_eq_self, Measure.integral_comp_mul_left,
    smul_eq_mul, abs_of_pos (by positivity), soft_integral]
  ring

/-- Closed form of the actual pressure, (C.6), using the full-line
logarithmic kernel and the Basel sum. -/
theorem pressure_formula {u v : ℝ} (hv : 0 < v) (he : Real.exp (2*u)-1 = Real.cosh v) :
    kacPressure u = 1/8 + v^2 / (2*π^2) := by
  let f (x : ℝ) := Real.log (1+Real.cosh v * (Real.cosh x)⁻¹)
  have hi : kacPressureIntegrand u = fun t => f ((π/2)*t) := by
    funext t
    simp only [f,kacPressureIntegrand,kacSpectralWeight,he,div_mul_eq_mul_div]
  rw [kacPressure,hi,Measure.integral_comp_mul_left,smul_eq_mul,abs_of_pos (by positivity)]
  unfold f
  rw [kernel_integral hv]
  field_simp
  ring

end KacChapterSeven
