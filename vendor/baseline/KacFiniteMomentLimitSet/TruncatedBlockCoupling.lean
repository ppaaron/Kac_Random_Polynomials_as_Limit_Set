import KacFiniteMomentLimitSet.StandardizedTruncation
import KacFiniteMomentLimitSet.UniformBoundedBlockMGFCoupling

set_option autoImplicit false

/-! Uniform Gaussian block couplings for the actual changing conditional
truncations of a finite-power-moment law, after centering and scaling.
This supplies finite-block probability input, rather than postulating a
strong-approximation theorem for the changing laws. -/

open MeasureTheory ProbabilityTheory Filter KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem eventually_truncation_variance_unit_bounds
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 < p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1) :
    ∀ᶠ B : ℝ in atTop, 1 ≤ B ∧ 1 / 2 ≤ ν.real (truncationSet B) ∧
      1 / 2 ≤ truncationVariance ν B ∧ truncationVariance ν B ≤ 3 / 2 := by
  let M := ∫ x : ℝ, |x| ^ p ∂ν
  let C := 4 * M + 4 * M ^ 2
  have hLimit : Tendsto (fun B : ℝ => C * B ^ (2 - p)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < p - 2 by linarith)).const_mul C
    simpa only [mul_zero, neg_sub] using h
  filter_upwards [eventually_truncation_mass_lower (show 0 < p by linarith) hM,
    hLimit.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with B hRegular hSmall
  have hVar := (truncation_variance_bound hRegular.1 hp.le hM hMean hSecond hRegular.2).trans hSmall
  have hAbs := abs_le.mp hVar
  exact ⟨hRegular.1, hRegular.2, by linarith only [hAbs.1], by linarith only [hAbs.2]⟩

theorem uniform_standardized_truncation_block_coupling
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 < p) (hp₁ : p < 3)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1) :
    ∃ B₀ A : ℝ, 1 ≤ B₀ ∧ 0 < A ∧ ∀ B : ℝ, B₀ ≤ B → ∀ d > (0 : ℕ),
      4 * B ≤ Real.sqrt (d : ℝ) →
      ∃ P : Measure ((Fin d → ℝ) × (Fin d → ℝ)), IsProbabilityMeasure P ∧
        P.map Prod.fst = Measure.infinitePi (fun _ : Fin d => standardizedTruncationLaw ν B) ∧
        P.map Prod.snd = standardGaussianFinProduct d ∧
        ∀ t : ℝ, |t| ≤ (1 / 16 : ℝ) / Real.sqrt (d : ℝ) →
          Integrable (fun z => Real.exp (t * finiteBlockTotalError z)) P ∧
          mgf finiteBlockTotalError P t ≤ Real.exp (t ^ 2 * (A * (d : ℝ) ^ (1 - (p - 2) / 512))) := by
  let Mp := ∫ x : ℝ, |x| ^ p ∂ν
  let M := ((2 : ℝ) ^ p * (2 * Mp + (2 * Mp) ^ p)) / (1 / 2 : ℝ) ^ p
  have hMp : 0 ≤ Mp := integral_nonneg (fun _ => by positivity)
  have hM₀ : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨A, hA, hBlock⟩ := uniform_bounded_finite_block_mgf_coupling
    (show 0 < p - 2 by linarith) (show p - 2 ≤ 1 by linarith) hM₀
  have hExponent : 2 + (p - 2) = p := by ring
  simp only [hExponent] at hBlock
  obtain ⟨B₀, hRegular⟩ := eventually_atTop.mp (eventually_truncation_variance_unit_bounds hp hM hMean hSecond)
  refine ⟨B₀, A, (hRegular B₀ le_rfl).1, hA, ?_⟩
  intro B hB d hd hSize
  obtain ⟨hB₁, hMass, hV, _⟩ := hRegular B hB
  letI := standardizedTruncationLaw_probability hMass
  have hPower := standardized_truncation_power_moment_bound hB₁ hp.le hM hMean hMass hV
  have hUnit := standardized_truncation_unit_moments hp.le hM hMass (by linarith : 0 < truncationVariance ν B)
  have hBound := standardized_truncation_ae_bounded (zero_le_one.trans hB₁) (by linarith : 1 ≤ p) hM hMass hV
  exact hBlock (standardizedTruncationLaw ν B) (4 * B) hBound hPower.1 hUnit.1 hUnit.2 hPower.2 d hd hSize

end KacFiniteMomentLimitSet
