import KacLimitSet2611.NormalizedSmoothMomentComparison
import KacLimitSet2611.SmoothCDFGap
import KacLimitSet2611.ExponentialCoefficientLaw

/-! Quantitative scalar normal approximation with finite absolute
exponential moments. The smoothing argument gives a polynomial rate
sufficient for a scalar transport estimate. -/
open MeasureTheory ProbabilityTheory

namespace KacLimitSet2611

theorem hasAbsoluteExponentialMoment_standardGaussian :
    HasAbsoluteExponentialMoment (gaussianReal 0 1) := by
  refine ⟨1,zero_lt_one,?_⟩
  have h₁ := integrable_exp_mul_gaussianReal (μ:=0) (v:=1) 1
  have h₂ := integrable_exp_mul_gaussianReal (μ:=0) (v:=1) (-1)
  refine (h₁.add h₂).mono' (by fun_prop) (ae_of_all _ (fun x => ?_))
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  change Real.exp (1*|x|)≤Real.exp (1*x)+Real.exp ((-1)*x)
  simp only [one_mul,neg_one_mul]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos h]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem integral_standardGaussian_sq :
    (∫ x : ℝ,x^2 ∂gaussianReal 0 1)=1 := by
  have h := variance_fun_id_gaussianReal (μ:=0) (v:=1)
  rw [variance_eq_integral (X:=fun x : ℝ => x) measurable_id.aemeasurable,integral_id_gaussianReal,NNReal.coe_one] at h
  simpa only [sub_zero] using h

theorem exists_standardized_convolution_cdf_gaussian_rate
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hExp : HasAbsoluteExponentialMoment ν)
    (hmean : (∫ x : ℝ,x ∂ν)=0) (hsq : (∫ x : ℝ,x^2 ∂ν)=1) :
    ∃ C > (0:ℝ), ∀ (n : ℕ), 0 < n → ∀ z : ℝ,
      |cdf (normalizedConvolutionLaw ν n) z-cdf (gaussianReal 0 1) z|≤C*(n:ℝ)^(-1/8:ℝ) := by
  obtain ⟨B,hB,hDer⟩ := exists_uniform_smoothCDFCutoff_third_bound
  let G := gaussianReal 0 1
  let A := (∫ x : ℝ,|x|^3 ∂ν)+(∫ x : ℝ,|x|^3 ∂G)
  let D := (B/6)*A
  let C := standardGaussianDensityPeak+D
  have hA : 0 ≤ A := add_nonneg (integral_nonneg (fun x => by positivity))
    (integral_nonneg (fun x => by positivity))
  have hD : 0 ≤ D := by unfold D; positivity
  have hC : 0 < C := add_pos_of_pos_of_nonneg standardGaussianDensityPeak_pos hD
  have hν₁ : Integrable (fun x : ℝ => x) ν :=
    by simpa only [pow_one] using hasAbsoluteExponentialMoment_integrable_pow hExp 1
  have hν₂ : Integrable (fun x : ℝ => x^2) ν := hasAbsoluteExponentialMoment_integrable_pow hExp 2
  have hν₃ : Integrable (fun x : ℝ => |x|^3) ν := by
    obtain ⟨a,ha,h⟩ := hExp
    exact integrable_abs_pow_of_abs_exp ha h 3
  have hG₁ : Integrable (fun x : ℝ => x) G := by
    simpa only [pow_one] using hasAbsoluteExponentialMoment_integrable_pow
      hasAbsoluteExponentialMoment_standardGaussian 1
  have hG₂ : Integrable (fun x : ℝ => x^2) G :=
    hasAbsoluteExponentialMoment_integrable_pow hasAbsoluteExponentialMoment_standardGaussian 2
  have hG₃ : Integrable (fun x : ℝ => |x|^3) G := by
    obtain ⟨a,ha,h⟩ := hasAbsoluteExponentialMoment_standardGaussian
    exact integrable_abs_pow_of_abs_exp ha h 3
  have hM : (∫ x : ℝ,x ∂ν)=(∫ x : ℝ,x ∂G) := hmean.trans integral_id_gaussianReal.symm
  have hV : (∫ x : ℝ,x^2 ∂ν)=(∫ x : ℝ,x^2 ∂G) := hsq.trans integral_standardGaussian_sq.symm
  refine ⟨C,hC,?_⟩
  intro n hn z
  let e := (n:ℝ)^(-1/8:ℝ)
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have he : 0 < e := Real.rpow_pos_of_pos hn₀ _
  have hScale : e^3*Real.sqrt (n:ℝ)=e⁻¹ := by
    unfold e
    rw [←Real.rpow_natCast,←Real.rpow_mul hn₀.le,Real.sqrt_eq_rpow,
      ←Real.rpow_add hn₀,←Real.rpow_neg hn₀.le]
    congr 1; norm_num
  have hGap (x : ℝ) :
      |(∫ y,smoothCDFCutoff x e y ∂normalizedConvolutionLaw ν n)-
        (∫ y,smoothCDFCutoff x e y ∂G)|≤D*e := by
    have hf (k : ℕ) : ContDiff ℝ k (smoothCDFCutoff x e) := contDiff_smoothCDFCutoff x e k
    have hfB (y : ℝ) : |smoothCDFCutoff x e y|≤1 := by
      rw [abs_of_nonneg (smoothCDFCutoff_bounds x e y).1]
      exact (smoothCDFCutoff_bounds x e y).2
    have h := abs_integral_normalizedConvolution_gap ν G hν₁ hG₁ hν₂ hG₂ hν₃ hG₃ hM hV
      hf hfB (hDer x e he) hn
    change |(∫ y,smoothCDFCutoff x e y ∂normalizedConvolutionLaw ν n)-
      (∫ y,smoothCDFCutoff x e y ∂normalizedConvolutionLaw (gaussianReal 0 1) n)| ≤
      (B/e^3/6)*A/Real.sqrt (n:ℝ) at h
    rw [normalizedConvolutionLaw_standardGaussian hn] at h
    refine h.trans_eq ?_
    calc
      _ = D/(e^3*Real.sqrt (n:ℝ)) := by unfold D; field_simp [he.ne',(Real.sqrt_pos.mpr hn₀).ne']
      _ = _ := by rw [hScale,div_inv_eq_mul]
  refine (abs_cdf_sub_gaussian_le_of_smoothCDFCutoff_gap _ he hGap z).trans_eq ?_
  unfold C
  rw [add_mul]

end KacLimitSet2611

