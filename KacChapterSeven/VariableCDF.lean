import KacFiniteMomentLimitSet.UniformFractionalCDF

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

/-- A bound for triangular arrays. The smoothing width can vary with
the third moment, unlike the fixed moment bound in UniformFractionalCDF. -/
theorem variable_moment_cdf :
    ∃ D > (0:ℝ), ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      Integrable (fun x : ℝ => |x| ^ (2 + (1:ℝ))) ν →
      (∫ x : ℝ, x ∂ν) = 0 → (∫ x : ℝ, x ^ 2 ∂ν) = 1 →
      ∀ n > (0 : ℕ), ∀ e ∈ Ioc (0:ℝ) 1,
      ((∫ x : ℝ, |x| ^ (2 + (1:ℝ)) ∂ν) +
        ∫ x : ℝ, |x| ^ (2 + (1:ℝ)) ∂gaussianReal 0 1) * (n:ℝ)^(-(1:ℝ)/2) ≤ e^4 →
      ∀ z : ℝ, |cdf (normalizedConvolutionLaw ν n) z - cdf (gaussianReal 0 1) z| ≤ D * e := by
  obtain ⟨B,hB,hDer⟩ := exists_uniform_smoothCDFCutoff_second_and_third_bound
  refine ⟨standardGaussianDensityPeak+B,add_pos standardGaussianDensityPeak_pos hB,?_⟩
  intro ν _ hMoment hMean hSecond n hn e he' hScale z
  obtain ⟨he,he₁⟩ := he'
  let γ := (1:ℝ)
  have hγ : 0 < γ := by norm_num [γ]
  have hγ₁ : γ ≤ 1 := le_rfl
  let G := gaussianReal 0 1
  have hGp : Integrable (fun x : ℝ => |x| ^ (2 + γ)) G :=
    integrable_abs_rpow_standardGaussian_of_le_three (by linarith) (by linarith)
  have hLν := memLp_two_of_second_moment_one (μ := ν) measurable_id hSecond
  have hLG := memLp_two_of_second_moment_one (μ := G) measurable_id integral_standardGaussian_sq
  let A := (∫ x : ℝ, |x| ^ (2 + γ) ∂ν) + ∫ x : ℝ, |x| ^ (2 + γ) ∂G
  change A * (n:ℝ) ^ (-γ / 2) ≤ e^4 at hScale
  have hGap (y : ℝ) :
      |(∫ x, smoothCDFCutoff y e x ∂normalizedConvolutionLaw ν n) -
        (∫ x, smoothCDFCutoff y e x ∂G)| ≤ B * e := by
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
    rw [mul_assoc] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hScale
      (show 0 ≤ B/e^3 by positivity)).trans_eq (by field_simp))
  have hCDF := abs_cdf_sub_gaussian_le_of_smoothCDFCutoff_gap _ he hGap z
  linarith only [hCDF]

end KacChapterSeven
