import KacLimitSet2611.L2RandomMoments

/-! Closure of actual real Gaussian random variables under L2 limits.
The proof uses an almost-everywhere convergent subsequence and dominated
characteristic functions, together with continuity of actual moments. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace

namespace KacLimitSet2611

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem real_gaussian_charFun_formula {X : Ω → ℝ} (hX : HasGaussianLaw X μ) (t : ℝ) :
    charFun (μ.map X) t = Complex.exp
      (((∫ ω, X ω ∂μ) * t : ℝ) * Complex.I - ((t^2 * variance X μ : ℝ) : ℂ) / 2) := by
  have h := hX.charFun_map_eq t
  change charFun (μ.map X) t = Complex.exp
    (((∫ ω, X ω * t ∂μ) : ℝ) * Complex.I -
      ((variance (fun ω => X ω * t) μ : ℝ) : ℂ) / 2) at h
  simp only [integral_mul_const, variance_mul_const] at h
  simpa only [mul_comm] using h

omit [IsProbabilityMeasure μ] in
theorem charFun_map_eq_integral_real (f : Lp ℝ 2 μ) (t : ℝ) :
    charFun (μ.map f) t = ∫ ω, Complex.exp (((t * f ω : ℝ) : ℂ) * Complex.I) ∂μ := by
  rw [charFun_apply_real, integral_map (Lp.memLp f).aemeasurable (by fun_prop)]
  simp only [Complex.ofReal_mul]

theorem gaussianL2_limit {f : ℕ → Lp ℝ 2 μ} {g : Lp ℝ 2 μ}
    (hf : ∀ n, HasGaussianLaw (f n) μ) (hlim : Tendsto f atTop (𝓝 g)) :
    HasGaussianLaw g μ := by
  obtain ⟨s, hs, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  apply (hasGaussianLaw_iff_charFun_map_eq (Lp.memLp g).aemeasurable).mpr
  intro t
  have hcf : Tendsto (fun n => charFun (μ.map (f (s n))) t) atTop
      (𝓝 (charFun (μ.map g) t)) := by
    simp_rw [charFun_map_eq_integral_real]
    apply tendsto_integral_of_dominated_convergence (fun _ : Ω => (1 : ℝ))
    · intro n
      fun_prop
    · exact integrable_const 1
    · intro n
      filter_upwards with ω
      exact (Complex.norm_exp_ofReal_mul_I (t * f (s n) ω)).le
    · filter_upwards [hae] with ω hω
      exact Complex.continuous_exp.continuousAt.tendsto.comp
        (((Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_const_nhds.mul hω))).mul_const Complex.I)
  have hm := (continuous_l2_integral (μ := μ)).tendsto g |>.comp (hlim.comp hs.tendsto_atTop)
  have hv := (continuous_l2_variance (μ := μ)).tendsto g |>.comp (hlim.comp hs.tendsto_atTop)
  have hformula : Tendsto (fun n => Complex.exp
      (((∫ ω, f (s n) ω ∂μ) * t : ℝ) * Complex.I -
        ((t^2 * variance (f (s n)) μ : ℝ) : ℂ) / 2)) atTop
      (𝓝 (Complex.exp (((∫ ω, g ω ∂μ) * t : ℝ) * Complex.I -
        ((t^2 * variance g μ : ℝ) : ℂ) / 2))) := by
    apply Complex.continuous_exp.continuousAt.tendsto.comp
    exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hm.mul_const t)).mul_const _).sub
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hv.const_mul (t^2))).div_const 2)
  simp_rw [real_gaussian_charFun_formula (hf _)] at hcf
  have he := tendsto_nhds_unique hcf hformula
  change charFun (μ.map g) t = Complex.exp
    (((∫ ω, g ω * t ∂μ) : ℝ) * Complex.I -
      ((variance (fun ω => g ω * t) μ : ℝ) : ℂ) / 2)
  rw [integral_mul_const, variance_mul_const]
  simpa only [mul_comm] using he

end KacLimitSet2611
