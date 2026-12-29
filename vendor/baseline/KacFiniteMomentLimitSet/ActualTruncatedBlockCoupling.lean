import KacFiniteMomentLimitSet.RestoreTruncatedCoupling
import KacFiniteMomentLimitSet.TruncatedBlockCoupling

set_option autoImplicit false

/-! Uniform finite-block Gaussian couplings of the filled coefficients
themselves. The error subtracts the truncation mean and uses the correct
truncation standard deviation on the Gaussian side. -/

open MeasureTheory ProbabilityTheory Filter KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem uniform_actual_truncated_block_coupling
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 < p) (hp₁ : p < 3)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1) :
    ∃ B₀ A : ℝ, 1 ≤ B₀ ∧ 0 < A ∧ ∀ B : ℝ, B₀ ≤ B → ∀ d > (0 : ℕ),
      4 * B ≤ Real.sqrt (d : ℝ) →
      ∃ Q : Measure ((Fin d → ℝ) × (Fin d → ℝ)), IsProbabilityMeasure Q ∧
        Q.map Prod.fst = Measure.infinitePi (fun _ : Fin d => smallCoefficientLaw ν B) ∧
        Q.map Prod.snd = standardGaussianFinProduct d ∧
        ∀ t : ℝ, |t| ≤ (1 / 32 : ℝ) / Real.sqrt (d : ℝ) →
          Integrable (fun z => Real.exp (t * conditionalBlockError ν B z)) Q ∧
          mgf (conditionalBlockError ν B) Q t ≤ Real.exp (t ^ 2 * (A * (d : ℝ) ^ (1 - (p - 2) / 512))) := by
  obtain ⟨B₁, A, hB₁, hA, hStd⟩ := uniform_standardized_truncation_block_coupling hp hp₁ hM hMean hSecond
  obtain ⟨B₂, hRegular⟩ := eventually_atTop.mp (eventually_truncation_variance_unit_bounds hp hM hMean hSecond)
  refine ⟨max B₁ B₂, 4 * A, hB₁.trans (le_max_left _ _), by positivity, ?_⟩
  intro B hB d hd hSize
  have hB₁' : B₁ ≤ B := (le_max_left B₁ B₂).trans hB
  have hB₂' : B₂ ≤ B := (le_max_right B₁ B₂).trans hB
  obtain ⟨_, hMass, hV, hVUpper⟩ := hRegular B hB₂'
  have hVPos : 0 < truncationVariance ν B := by linarith
  have hσ : 0 < Real.sqrt (truncationVariance ν B) := Real.sqrt_pos.mpr hVPos
  have hσUpper : Real.sqrt (truncationVariance ν B) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  obtain ⟨P, hP, hFirst, hSecondLaw, hMgf⟩ := hStd B hB₁' d hd hSize
  letI : IsProbabilityMeasure P := hP
  obtain ⟨Q, hQ, hQFirst, hQSecond, hExact⟩ := restore_truncated_finite_coupling hMass hVPos P hFirst hSecondLaw
  refine ⟨Q, hQ, hQFirst, hQSecond, ?_⟩
  intro t ht
  have hd₀ : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hScale : |Real.sqrt (truncationVariance ν B) * t| ≤ (1 / 16 : ℝ) / Real.sqrt (d : ℝ) := by
    rw [abs_mul, abs_of_pos hσ]
    calc
      _ ≤ Real.sqrt (truncationVariance ν B) * ((1 / 32 : ℝ) / Real.sqrt (d : ℝ)) :=
        mul_le_mul_of_nonneg_left ht hσ.le
      _ ≤ 2 * ((1 / 32 : ℝ) / Real.sqrt (d : ℝ)) :=
        mul_le_mul_of_nonneg_right hσUpper (by positivity)
      _ = _ := by ring
  have hBase := hMgf (Real.sqrt (truncationVariance ν B) * t) hScale
  refine ⟨(hExact t).1.mpr hBase.1, ?_⟩
  rw [(hExact t).2]
  refine hBase.2.trans (Real.exp_le_exp.mpr ?_)
  have hSquare : Real.sqrt (truncationVariance ν B) ^ 2 ≤ 4 := by
    nlinarith only [Real.sq_sqrt hVPos.le, hVUpper]
  have hBound := mul_le_mul_of_nonneg_right hSquare
    (show 0 ≤ t ^ 2 * A * (d : ℝ) ^ (1 - (p - 2) / 512) by positivity)
  nlinarith only [hBound]

end KacFiniteMomentLimitSet
