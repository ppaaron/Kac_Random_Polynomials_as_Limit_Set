import KacLimitSet2611.GaussianSignDifference

/-! The standard Gaussian translation formula and differentiation of its
exponential tilt under a bounded observable. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace KacLimitSet2611

theorem standardGaussianPDFReal_mul_tilt (s x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (s*x-s^2/2) = gaussianPDFReal 0 1 (x-s) := by
  rw [standardGaussianPDFReal_formula x, standardGaussianPDFReal_formula (x-s),
    mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem integral_standardGaussian_translate (s : ℝ) (q : ℝ → ℝ) :
    (∫ x, q (x+s) ∂gaussianReal 0 1) =
      ∫ x, Real.exp (s*x-s^2/2) * q x ∂gaussianReal 0 1 := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0),
    integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0)]
  simp_rw [smul_eq_mul, ← mul_assoc, standardGaussianPDFReal_mul_tilt]
  have h := integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun x : ℝ => gaussianPDFReal 0 1 (x-s) * q x) s
  simpa only [add_sub_cancel_right] using h

theorem integrable_exp_abs_of_standardGaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {U : Ω → ℝ} (hU : HasLaw U (gaussianReal 0 1) μ) (s : ℝ) :
    Integrable (fun ω => Real.exp (s*|U ω|)) μ := by
  have he : IdentDistrib U (id : ℝ → ℝ) μ (gaussianReal 0 1) :=
    ⟨hU.aemeasurable, aemeasurable_id, by rw [Measure.map_id, hU.map_eq]⟩
  have hi (t : ℝ) : Integrable (fun ω => Real.exp (t*U ω)) μ := by
    have hm : Measurable (fun x : ℝ => Real.exp (t*x)) := (measurable_const.mul measurable_id).exp
    exact (he.comp hm).integrable_iff.mpr (integrable_exp_mul_gaussianReal t)
  apply ((hi s).add (hi (-s))).mono'
    (aemeasurable_const.mul hU.aemeasurable.abs).exp.aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), Pi.add_apply]
  rcases le_or_gt 0 (U ω) with hp | hn
  · rw [abs_of_nonneg hp]
    exact le_add_of_nonneg_right (Real.exp_nonneg _)
  · rw [abs_of_neg hn, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_nonneg _)

private theorem norm_gaussian_tiltDerivative_le {s x z C : ℝ}
    (hs : |s| ≤ 1) (hz : ‖z‖ ≤ C) :
    ‖((x-s) * Real.exp (s*x-s^2/2))*z‖ ≤ Real.exp (2*|x|)*C := by
  have h1 : |x-s| ≤ Real.exp |x| := (abs_sub _ _).trans
    ((add_le_add le_rfl hs).trans (Real.add_one_le_exp |x|))
  have h2 : s*x-s^2/2 ≤ |x| := by
    have hprod : s*x ≤ |x| := (le_abs_self _).trans (by
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (abs_nonneg x))
    exact (sub_le_self _ (by positivity)).trans hprod
  rw [norm_mul, norm_mul, Real.norm_eq_abs (x-s), Real.norm_eq_abs (Real.exp _),
    abs_of_nonneg (Real.exp_nonneg _), show 2*|x| = |x|+|x| by ring, Real.exp_add]
  gcongr

theorem hasDerivAt_integral_gaussian_tilt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U H : Ω → ℝ}
    (hU : HasLaw U (gaussianReal 0 1) μ) (hH : Measurable H) {C : ℝ} (hC : ∀ ω, ‖H ω‖ ≤ C) :
    HasDerivAt (fun s => ∫ ω, Real.exp (s*U ω-s^2/2)*H ω ∂μ) (∫ ω, U ω*H ω ∂μ) 0 := by
  let F (s : ℝ) (ω : Ω) := Real.exp (s*U ω-s^2/2)*H ω
  let F' (s : ℝ) (ω : Ω) := ((U ω-s)*Real.exp (s*U ω-s^2/2))*H ω
  have hm (s : ℝ) : AEStronglyMeasurable (F s) μ :=
    (((aemeasurable_const.mul hU.aemeasurable).sub aemeasurable_const).exp.mul hH.aemeasurable).aestronglyMeasurable
  have h0 : Integrable (F 0) μ := by
    simpa only [F, zero_mul, zero_pow (by decide : (2:ℕ) ≠ 0), zero_div, sub_zero, Real.exp_zero, one_mul] using
      (integrable_const C).mono' hH.aestronglyMeasurable (Eventually.of_forall hC)
  have hm' : AEStronglyMeasurable (F' 0) μ :=
    ((hU.aemeasurable.sub aemeasurable_const).mul
      (((aemeasurable_const.mul hU.aemeasurable).sub aemeasurable_const).exp.mul hH.aemeasurable)).aestronglyMeasurable.congr
        (Eventually.of_forall (fun _ => (mul_assoc _ _ _).symm))
  have hs : Ioo (-1:ℝ) 1 ∈ 𝓝 0 := Ioo_mem_nhds (by norm_num) zero_lt_one
  have hbound : ∀ᵐ ω ∂μ, ∀ s ∈ Ioo (-1:ℝ) 1, ‖F' s ω‖ ≤ Real.exp (2*|U ω|)*C :=
    Eventually.of_forall (fun ω s hs => norm_gaussian_tiltDerivative_le
      (abs_le.mpr ⟨hs.1.le,hs.2.le⟩) (hC ω))
  have hd : ∀ᵐ ω ∂μ, ∀ s ∈ Ioo (-1:ℝ) 1, HasDerivAt (fun r => F r ω) (F' s ω) s := by
    filter_upwards with ω
    intro s _
    have h := ((((hasDerivAt_id s).mul_const (U ω)).sub
      ((hasDerivAt_pow 2 s).div_const 2)).exp).mul_const (H ω)
    convert h using 1
    simp only [F', Pi.sub_apply, id_eq]
    ring
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs (Eventually.of_forall hm) h0 hm'
    hbound ((integrable_exp_abs_of_standardGaussian hU 2).mul_const C) hd).2
  simpa only [F,F',zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,sub_zero,Real.exp_zero,mul_one] using h

end KacLimitSet2611
