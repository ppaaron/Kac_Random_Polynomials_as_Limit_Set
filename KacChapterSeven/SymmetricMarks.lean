import KacChapterSeven.MarkJacobian

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def signedAverage (f : ℝ → ℝ) (w z : ℝ) :=
  (f (markAmplitude w z - 1) + f (-(markAmplitude w z - 1)))/2

theorem symmetric_half {a : ℝ} (ha : 0 ≤ a) {f : ℝ → ℝ} (hm : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) :
    (∫ x, f x ∂symmetricPart a) =
      (∫ x in Icc (0:ℝ) a, (1+|x|)^(-(1+alpha))*f x) +
      ∫ x in Icc (0:ℝ) a, (1+|x|)^(-(1+alpha))*f (-x) := by
  let F (x : ℝ) := (1+|x|)^(-(1+alpha))*f x
  have hi (u v : ℝ) (h : u ≤ v) : IntervalIntegrable F volume u v := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr
    have hf : Measurable F := by unfold F; fun_prop
    apply Integrable.of_bound hf.aestronglyMeasurable 1
    refine ae_of_all _ fun x => ?_
    unfold F
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1+|x|)^(-(1+alpha)))]
    exact (mul_le_of_le_one_right (by positivity) (hb x)).trans
      (Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith [alpha_pos]))
  have he : (∫ x, f x ∂symmetricPart a) = ∫ x in Icc (-a) a, F x := by
    rw [symmetricPart,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    apply integral_congr_ae
    filter_upwards with x
    rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  have h₀ := neg_nonpos.mpr ha
  have ht : (fun x => (1+|x|)^(-(1+alpha))*f (-x)) = fun x => F (-x) := by
    ext x
    simp [F]
  rw [he,ht,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (h₀.trans ha),
    ←intervalIntegral.integral_add_adjacent_intervals (hi _ _ h₀) (hi _ _ ha),
    add_comm,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le ha,
    integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_comp_neg,neg_zero]

theorem uniform_marks {a w : ℝ} (hw : 0 < w) (ha : 0 ≤ a)
    {f : ℝ → ℝ} (hm : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    (∫ z in Icc (clockCut w a) w, signedAverage f w z) =
      w*alpha/2*(∫ x, f x ∂symmetricPart a) := by
  let μ := volume.restrict (Icc (clockCut w a) w)
  have hi : Integrable (fun z => f (markAmplitude w z - 1)) μ :=
    Integrable.of_bound (Measurable.aestronglyMeasurable (by unfold markAmplitude; fun_prop))
      1 (ae_of_all _ fun z => hb _)
  have hj : Integrable (fun z => f (-(markAmplitude w z - 1))) μ :=
    Integrable.of_bound (Measurable.aestronglyMeasurable (by unfold markAmplitude; fun_prop))
      1 (ae_of_all _ fun z => hb _)
  unfold signedAverage
  rw [integral_div,integral_add hi hj,mark_jacobian hw ha f,
    mark_jacobian hw ha (fun x => f (-x)),symmetric_half ha hm hb]
  ring

theorem uniform_total {a w : ℝ} (hw : 0 < w) (ha : 0 ≤ a) :
    w*alpha/2 * (symmetricPart a).real univ = w-clockCut w a := by
  have h := uniform_marks hw ha (measurable_const (a:=(1:ℝ))) (fun _ => by simp)
  simp only [signedAverage,show ((1:ℝ)+1)/2=1 by norm_num] at h
  rw [setIntegral_const,integral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one,Real.volume_real_Icc,max_eq_left
      (sub_nonneg.mpr (clockCut_bounds hw ha).2)] at h
  exact h.symm

end KacChapterSeven
