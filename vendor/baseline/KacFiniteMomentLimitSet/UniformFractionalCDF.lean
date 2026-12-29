import KacLimitSet2611.FractionalConvolutionCDF
import KacLimitSet2611.WeakCoefficientEnvelope

set_option autoImplicit false

/-! Quantitative normal approximation with one constant for every centered
unit-variance law with a common bound on its (2+gamma)-moment. This exposes
the uniformity needed when the truncated law changes with the block. -/

open MeasureTheory ProbabilityTheory KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem uniform_standardized_convolution_cdf_fractional_rate
    {γ M : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hM : 0 ≤ M) :
    ∃ C > (0 : ℝ), ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      Integrable (fun x : ℝ => |x| ^ (2 + γ)) ν →
      (∫ x : ℝ, x ∂ν) = 0 → (∫ x : ℝ, x ^ 2 ∂ν) = 1 →
      (∫ x : ℝ, |x| ^ (2 + γ) ∂ν) ≤ M →
      ∀ n > (0 : ℕ), ∀ z : ℝ,
        |cdf (normalizedConvolutionLaw ν n) z - cdf (gaussianReal 0 1) z| ≤ C * (n : ℝ) ^ (-γ / 8) := by
  obtain ⟨B, hB, hDer⟩ := exists_uniform_smoothCDFCutoff_second_and_third_bound
  let G := gaussianReal 0 1
  have hGp : Integrable (fun x : ℝ => |x| ^ (2 + γ)) G :=
    integrable_abs_rpow_standardGaussian_of_le_three (by linarith) (by linarith)
  let AG := M + ∫ x : ℝ, |x| ^ (2 + γ) ∂G
  have hAG : 0 ≤ AG := add_nonneg hM (integral_nonneg (fun _ => by positivity))
  let C := standardGaussianDensityPeak + B * AG
  refine ⟨C, add_pos_of_pos_of_nonneg standardGaussianDensityPeak_pos (mul_nonneg hB.le hAG), ?_⟩
  intro ν _ hMoment hMean hSecond hMomentBound n hn z
  have hLν := memLp_two_of_second_moment_one (μ := ν) measurable_id hSecond
  have hLG := memLp_two_of_second_moment_one (μ := G) measurable_id integral_standardGaussian_sq
  let A := (∫ x : ℝ, |x| ^ (2 + γ) ∂ν) + ∫ x : ℝ, |x| ^ (2 + γ) ∂G
  have hA : A ≤ AG := by dsimp [A, AG]; linarith only [hMomentBound]
  let e := (n : ℝ) ^ (-γ / 8)
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have he : 0 < e := Real.rpow_pos_of_pos hn₀ _
  have he₁ : e ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
      hn₁ (show -γ / 8 ≤ (0 : ℝ) by linarith)
  have hScale : (n : ℝ) ^ (-γ / 2) = e ^ 3 * e := by
    unfold e
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn₀.le, ← Real.rpow_add hn₀]
    congr 1
    norm_num
    ring
  have hGap (y : ℝ) :
      |(∫ x, smoothCDFCutoff y e x ∂normalizedConvolutionLaw ν n) -
        (∫ x, smoothCDFCutoff y e x ∂G)| ≤ (B * A) * e := by
    have hf (k : ℕ) : ContDiff ℝ k (smoothCDFCutoff y e) := contDiff_smoothCDFCutoff y e k
    have hfB (x : ℝ) : |smoothCDFCutoff y e x| ≤ 1 := by
      rw [abs_of_nonneg (smoothCDFCutoff_bounds y e x).1]
      exact (smoothCDFCutoff_bounds y e x).2
    have h := abs_integral_normalizedConvolution_gap_fractional ν G
      (hLν.integrable (by norm_num)) (hLG.integrable (by norm_num))
      hLν.integrable_sq hLG.integrable_sq hγ hγ₁ hMoment hGp
      (hMean.trans integral_id_gaussianReal.symm) (hSecond.trans integral_standardGaussian_sq.symm)
      hf hfB (fun x => (hDer y e he he₁ x).1) (fun x => (hDer y e he he₁ x).2) hn
    change _ ≤ (B / e ^ 3) * A * (n : ℝ) ^ (-γ / 2) at h
    rw [show G = gaussianReal 0 1 from rfl, normalizedConvolutionLaw_standardGaussian hn] at h
    exact h.trans_eq (by rw [hScale]; field_simp [he.ne'])
  have hCDF := abs_cdf_sub_gaussian_le_of_smoothCDFCutoff_gap _ he hGap z
  change _ ≤ C * e
  have hCoef : standardGaussianDensityPeak + B * A ≤ C := by
    have h := mul_le_mul_of_nonneg_left hA hB.le
    dsimp only [C]
    linarith only [h]
  exact hCDF.trans (by nlinarith only [mul_le_mul_of_nonneg_right hCoef he.le])

end KacFiniteMomentLimitSet
