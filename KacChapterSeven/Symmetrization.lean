import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

/-- Adding a constant cannot restore a missing second moment. -/
theorem infinite_square_translate {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsq : ¬ Integrable (fun x : ℝ => x ^ 2) μ) (a : ℝ) :
    ¬ Integrable (fun x : ℝ => (x + a) ^ 2) μ := by
  intro h
  have ha : MemLp (fun _ : ℝ => a) 2 μ := memLp_const _
  have hm : MemLp (fun x : ℝ => x+a) 2 μ :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr h
  apply hsq
  apply (memLp_two_iff_integrable_sq (f := fun x : ℝ => x) (by fun_prop)).mp
  simpa only [Pi.sub_def, add_sub_cancel_right] using hm.sub ha

/-- An independent summand of any law does not restore a second moment. -/
theorem infinite_square_convolution {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hsq : ¬ Integrable (fun x : ℝ => x ^ 2) μ) :
    ¬ Integrable (fun x : ℝ => x ^ 2) (Measure.conv μ ν) := by
  intro h
  have hp : Integrable (fun z : ℝ × ℝ => (z.1 + z.2)^2) (μ.prod ν) :=
    h.comp_measurable (show Measurable (fun z : ℝ × ℝ => z.1 + z.2) by fun_prop)
  obtain ⟨y, hy⟩ := hp.prod_left_ae.exists
  exact infinite_square_translate hsq y hy

def symLaw (μ : Measure ℝ) : Measure ℝ :=
  Measure.conv μ (μ.map ((-1 : ℝ) * ·))

theorem symLaw_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (symLaw μ) := by
  letI : IsProbabilityMeasure (μ.map ((-1 : ℝ) * ·)) := Measure.isProbabilityMeasure_map (by fun_prop)
  unfold symLaw
  infer_instance

theorem symLaw_infinite {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : ¬ Integrable (fun x : ℝ => x ^ 2) μ) :
    ¬ Integrable (fun x : ℝ => x ^ 2) (symLaw μ) := by
  letI : IsProbabilityMeasure (μ.map ((-1 : ℝ) * ·)) := Measure.isProbabilityMeasure_map (by fun_prop)
  exact infinite_square_convolution h

theorem symLaw_charFun (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    (charFun (symLaw μ) t).re = ‖charFun μ t‖ ^ 2 := by
  letI : IsProbabilityMeasure (μ.map ((-1 : ℝ) * ·)) := Measure.isProbabilityMeasure_map (by fun_prop)
  rw [symLaw, charFun_conv, charFun_map_mul, neg_one_mul, charFun_neg,
      Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

theorem real_char_integral (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    (charFun μ t).re = ∫ x, Real.cos (t*x) ∂μ := by
  have hi : Integrable (fun x : ℝ => Complex.exp (↑(t*x) * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x =>
      (Complex.norm_exp_ofReal_mul_I _).le)
  rw [charFun_apply_real]
  simp_rw [← Complex.ofReal_mul]
  exact (integral_re hi).symm.trans (integral_congr_ae
    (ae_of_all _ fun x => Complex.exp_ofReal_mul_I_re _))

theorem integrable_cos_mul (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun x : ℝ => Real.cos (t*x)) μ :=
  Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => Real.abs_cos_le_one _)

end KacChapterSeven
