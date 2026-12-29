import KacLimitSet2611.FractionalTaylorMomentReplacement
import KacLimitSet2611.SmoothCutoffSecondDerivative
import KacLimitSet2611.StandardizedConvolutionCDFRate
import KacLimitSet2611.KacPairedLindleyRecurrence

/-! Polynomial scalar normal approximation under a finite \(2+\gamma\)
absolute moment, using the existing smooth cutoff and moment replacement. -/
open MeasureTheory ProbabilityTheory

namespace KacLimitSet2611

private theorem momentTaylorTwo_affine_scale {f : ℝ → ℝ}
    (hf : ∀ k : ℕ, ContDiff ℝ k f) (a z x : ℝ) :
    momentTaylorTwo (fun y => f (a*y+0)) z x = momentTaylorTwo f (a*z) (a*x) := by
  unfold momentTaylorTwo
  rw [iteratedDeriv_comp_affine_of_smooth hf a 0 1, iteratedDeriv_comp_affine_of_smooth hf a 0 2]
  simp only [add_zero,pow_one]
  ring

theorem abs_integral_normalizedConvolution_gap_fractional
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm₁ : Integrable (fun x : ℝ => x) μ) (hn₁ : Integrable (fun x : ℝ => x) ν)
    (hm₂ : Integrable (fun x : ℝ => x^2) μ) (hn₂ : Integrable (fun x : ℝ => x^2) ν)
    {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hmp : Integrable (fun x : ℝ => |x|^(2+γ)) μ) (hnp : Integrable (fun x : ℝ => |x|^(2+γ)) ν)
    (h₁ : (∫ x : ℝ,x ∂μ)=(∫ x : ℝ,x ∂ν)) (h₂ : (∫ x : ℝ,x^2 ∂μ)=(∫ x : ℝ,x^2 ∂ν))
    {f : ℝ → ℝ} (hf : ∀ k : ℕ, ContDiff ℝ k f)
    {B M : ℝ} (hB : ∀ x, |f x|≤B)
    (hM₂ : ∀ x, |iteratedDeriv 2 f x|≤M) (hM₃ : ∀ x, |iteratedDeriv 3 f x|≤M)
    {n : ℕ} (hn : 0 < n) :
    |(∫ x,f x ∂normalizedConvolutionLaw μ n)-(∫ x,f x ∂normalizedConvolutionLaw ν n)| ≤
      M*((∫ x : ℝ,|x|^(2+γ) ∂μ)+(∫ x : ℝ,|x|^(2+γ) ∂ν))*(n:ℝ)^(-γ/2) := by
  let s := Real.sqrt (n:ℝ)
  let t := s⁻¹
  let f₀ (x : ℝ) := f (t*x+0)
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have ht : 0 < t := inv_pos.mpr (Real.sqrt_pos_of_pos hn')
  have hf₀ : ContDiff ℝ 0 f₀ := (hf 0).comp (by fun_prop)
  let A := (∫ x : ℝ,|x|^(2+γ) ∂μ)+(∫ x : ℝ,|x|^(2+γ) ∂ν)
  have hRm (z x : ℝ) : |f₀ (z+x)-momentTaylorTwo f₀ z x| ≤
      (M*t^(2+γ))*|x|^(2+γ) := by
    change |f (t*(z+x)+0)-momentTaylorTwo (fun y => f (t*y+0)) z x| ≤ _
    rw [momentTaylorTwo_affine_scale hf,show t*(z+x)+0=t*z+t*x by ring]
    have h := abs_sub_momentTaylorTwo_le_fractional (hf 3) hγ hγ₁ hM₂ hM₃ (t*z) (t*x)
    rw [abs_mul,abs_of_pos ht,Real.mul_rpow ht.le (abs_nonneg _),← mul_assoc] at h
    exact h
  have hG (z : ℝ) : |(∫ x,f₀ (z+x) ∂μ)-(∫ x,f₀ (z+x) ∂ν)| ≤ (M*t^(2+γ))*A := by
    have hm : Measurable (fun x : ℝ => f₀ (z+x)) :=
      hf₀.continuous.measurable.comp (by fun_prop)
    exact abs_integral_difference_le_of_fractional_remainder μ ν (hRm z)
      (integrable_bounded_real hm (fun x => hB _))
      (integrable_bounded_real hm (fun x => hB _)) hm₁ hn₁ hm₂ hn₂ hmp hnp h₁ h₂
  have hGap := abs_integral_convolutionPower_gap μ ν hf₀.continuous.measurable
    (fun x => hB (t*x+0)) hG n 0
  simp only [zero_add] at hGap
  have he (ρ : Measure ℝ) : (∫ x,f x ∂normalizedConvolutionLaw ρ n)=
      ∫ x,f₀ x ∂realConvolutionPower ρ n := by
    unfold normalizedConvolutionLaw
    have hm : Measurable (fun x : ℝ => x/Real.sqrt (n:ℝ)) := measurable_id.div_const _
    rw [integral_map hm.aemeasurable (hf 0).continuous.measurable.aestronglyMeasurable]
    congr 1
    funext x
    change f (x/s)=f (s⁻¹*x+0)
    congr 1
    ring
  rw [he,he]
  have hPow : (n:ℝ)*t^(2+γ) = (n:ℝ)^(-γ/2) := by
    unfold t s
    rw [Real.sqrt_eq_rpow,← Real.rpow_neg hn'.le,← Real.rpow_mul hn'.le]
    calc
      _ = (n:ℝ)^(1:ℝ)*(n:ℝ)^(-(1/2:ℝ)*(2+γ)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hn']; congr 1; ring
  exact hGap.trans_eq (by
    change (n:ℝ)*(M*t^(2+γ)*A)=M*A*(n:ℝ)^(-γ/2)
    rw [← hPow]
    ring)

/-- The finite absolute moment of order \(2+\gamma\) gives the same
uniform CDF comparison on every finite block, with rate \(n^{-\gamma/8}\). -/
theorem exists_standardized_convolution_cdf_rate_of_fractional_moment
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hMoment : Integrable (fun x : ℝ => |x|^(2+γ)) ν)
    (hmean : (∫ x : ℝ,x ∂ν)=0) (hsq : (∫ x : ℝ,x^2 ∂ν)=1) :
    ∃ C > (0:ℝ), ∀ n > (0:ℕ), ∀ z : ℝ,
      |cdf (normalizedConvolutionLaw ν n) z-cdf (gaussianReal 0 1) z| ≤ C*(n:ℝ)^(-γ/8) := by
  obtain ⟨B,hB,hDer⟩ := exists_uniform_smoothCDFCutoff_second_and_third_bound
  let G := gaussianReal 0 1
  have hGp : Integrable (fun x : ℝ => |x|^(2+γ)) G := by
    obtain ⟨a,ha,hG⟩ := hasAbsoluteExponentialMoment_standardGaussian
    apply integrable_abs_rpow_of_le measurable_id (by positivity) (show 2+γ ≤ (3:ℝ) by linarith)
    simpa only [← Real.rpow_natCast] using integrable_abs_pow_of_abs_exp ha hG 3
  have hLν := memLp_two_of_second_moment_one (μ:=ν) measurable_id hsq
  have hLG := memLp_two_of_second_moment_one (μ:=G) measurable_id integral_standardGaussian_sq
  let A := (∫ x : ℝ,|x|^(2+γ) ∂ν)+(∫ x : ℝ,|x|^(2+γ) ∂G)
  have hA : 0 ≤ A := add_nonneg (integral_nonneg (fun _ => by positivity))
    (integral_nonneg (fun _ => by positivity))
  let C := standardGaussianDensityPeak+B*A
  refine ⟨C,add_pos_of_pos_of_nonneg standardGaussianDensityPeak_pos (mul_nonneg hB.le hA),?_⟩
  intro n hn z
  let e := (n:ℝ)^(-γ/8)
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hn₁ : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have he : 0 < e := Real.rpow_pos_of_pos hn' _
  have he₁ : e ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
      (x:=(n:ℝ)) hn₁ (show -γ/8 ≤ (0:ℝ) by linarith)
  have hScale : (n:ℝ)^(-γ/2) = e^3*e := by
    unfold e
    rw [← Real.rpow_natCast,← Real.rpow_mul hn'.le,← Real.rpow_add hn']
    congr 1
    norm_num
    ring
  have hGap (y : ℝ) :
      |(∫ x,smoothCDFCutoff y e x ∂normalizedConvolutionLaw ν n)-
        (∫ x,smoothCDFCutoff y e x ∂G)| ≤ (B*A)*e := by
    have hf (k : ℕ) : ContDiff ℝ k (smoothCDFCutoff y e) := contDiff_smoothCDFCutoff y e k
    have hfB (x : ℝ) : |smoothCDFCutoff y e x| ≤ 1 := by
      rw [abs_of_nonneg (smoothCDFCutoff_bounds y e x).1]
      exact (smoothCDFCutoff_bounds y e x).2
    have h := abs_integral_normalizedConvolution_gap_fractional ν G
      (hLν.integrable (by norm_num)) (hLG.integrable (by norm_num))
      hLν.integrable_sq hLG.integrable_sq hγ hγ₁ hMoment hGp
      (hmean.trans integral_id_gaussianReal.symm) (hsq.trans integral_standardGaussian_sq.symm)
      hf hfB (fun x => (hDer y e he he₁ x).1) (fun x => (hDer y e he he₁ x).2) hn
    change _ ≤ (B/e^3)*A*(n:ℝ)^(-γ/2) at h
    rw [show G=gaussianReal 0 1 from rfl,normalizedConvolutionLaw_standardGaussian hn] at h
    exact h.trans_eq (by rw [hScale]; field_simp [he.ne'])
  exact (abs_cdf_sub_gaussian_le_of_smoothCDFCutoff_gap _ he hGap z).trans_eq (by
    change _ = (standardGaussianDensityPeak+B*A)*e
    ring)

end KacLimitSet2611

