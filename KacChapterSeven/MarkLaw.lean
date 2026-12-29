import KacChapterSeven.InwardConstruction

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def activation (m : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / m) • Measure.dirac (1 : ℝ) +
    ENNReal.ofReal (1 - 1 / m) • Measure.dirac (0 : ℝ)

def intervalUniform : Measure ℝ := volume.restrict (Icc (1 : ℝ) 2)

def marked (b : ℝ) (z : ℝ × ℝ) := b * z.1 * z.2

theorem uniform_prob : IsProbabilityMeasure intervalUniform := by
  constructor
  norm_num [intervalUniform,Real.volume_Icc]

theorem activation_prob {m : ℝ} (hm : 2 ≤ m) : IsProbabilityMeasure (activation m) := by
  have h : 0 < m := by linarith
  have hh : 0 ≤ 1-1/m := by rw [sub_nonneg, div_le_iff₀ h]; linarith
  constructor
  simp only [activation, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    measure_univ, mul_one, ← ENNReal.ofReal_add (by positivity : 0 ≤ 1/m) hh]
  simp

theorem mark_prob {m : ℝ} (hm : 2 ≤ m) : IsProbabilityMeasure (markLaw m) := by
  letI := activation_prob hm
  letI := uniform_prob
  change IsProbabilityMeasure ((activation m).prod intervalUniform)
  infer_instance

theorem activation_integrable (m : ℝ) (f : ℝ → ℝ) : Integrable f (activation m) :=
  ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)

theorem activation_integral {m : ℝ} (hm : 2 ≤ m) (f : ℝ → ℝ) :
    (∫ x, f x ∂activation m) = 1/m * f 1 + (1-1/m) * f 0 := by
  have h : 0 < m := by linarith
  have hh : 0 ≤ 1-1/m := by rw [sub_nonneg, div_le_iff₀ h]; linarith
  have hi (x c : ℝ) : Integrable f (ENNReal.ofReal c • Measure.dirac x) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  rw [activation, integral_add_measure (hi _ _) (hi _ _)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal hh,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/m)]

theorem uniform_mean : (∫ x : ℝ, x ∂intervalUniform) = 3/2 := by
  rw [intervalUniform, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by norm_num : (1 : ℝ) ≤ 2), integral_id]
  norm_num

theorem uniform_square : (∫ x : ℝ, x^2 ∂intervalUniform) = 7/3 := by
  rw [intervalUniform, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by norm_num : (1 : ℝ) ≤ 2), integral_pow]
  norm_num

theorem marked_mem (b m : ℝ) : MemLp (marked b) 2 (markLaw m) := by
  apply (memLp_two_iff_integrable_sq (by unfold marked; fun_prop)).mpr
  have hi : Integrable (fun x : ℝ => x^2) intervalUniform :=
    (show Continuous (fun x : ℝ => x^2) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc
  simp only [marked, mul_pow]
  exact (activation_integrable m (fun x => b^2 * x^2)).mul_prod hi

theorem marked_mean {m : ℝ} (hm : 2 ≤ m) (b : ℝ) :
    (∫ z, marked b z ∂markLaw m) = (3/2) * (b/m) := by
  letI := activation_prob hm
  letI := uniform_prob
  change (∫ z, b * z.1 * z.2 ∂(activation m).prod intervalUniform) = _
  rw [integral_prod_mul (fun x => b*x) (fun y => y), activation_integral hm, uniform_mean]
  ring

theorem marked_norm {m : ℝ} (hm : 2 ≤ m) (b : ℝ) :
    (∫ z, ‖marked b z‖ ∂markLaw m) = (3/2) * (|b|/m) := by
  letI := activation_prob hm
  letI := uniform_prob
  have he : (∫ x : ℝ, |x| ∂intervalUniform) = 3/2 := by
    refine Eq.trans ?_ uniform_mean
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    exact abs_of_nonneg (zero_le_one.trans hx.1)
  change (∫ z, ‖b*z.1*z.2‖ ∂(activation m).prod intervalUniform) = _
  simp only [Real.norm_eq_abs, abs_mul]
  rw [integral_prod_mul (fun x => |b| * |x|) (fun y => |y|), activation_integral hm, he]
  rw [abs_one,abs_zero]
  ring

theorem marked_square {m : ℝ} (hm : 2 ≤ m) (b : ℝ) :
    (∫ z, (marked b z)^2 ∂markLaw m) = (7/3) * (b^2/m) := by
  letI := activation_prob hm
  letI := uniform_prob
  change (∫ z, (b*z.1*z.2)^2 ∂(activation m).prod intervalUniform) = _
  simp only [mul_pow]
  rw [integral_prod_mul (fun x => b^2*x^2) (fun y => y^2), activation_integral hm, uniform_square]
  ring

end KacChapterSeven
