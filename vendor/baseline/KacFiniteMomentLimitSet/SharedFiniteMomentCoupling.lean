import KacFiniteMomentLimitSet.SharedGaussianArray
import KacFiniteMomentLimitSet.ActualTruncatedBlockCoupling

set_option autoImplicit false

/-! Concrete common Gaussian arrays under a finite (2+epsilon)-moment.
The filled coefficient blocks have independent centered coupling errors
with a uniform local exponential bound. The arrays are independent of
the original sample's revealed large coefficients.

This is the probabilistic construction input to B.20. The analytic
remainder estimate and the gluing of all scales still require proofs. -/

open MeasureTheory ProbabilityTheory Filter KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem shared_finite_moment_gaussian_array
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 < p) (hp₁ : p < 3)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1) :
    ∃ B₀ A : ℝ, 1 ≤ B₀ ∧ 0 < A ∧ ∀ B : ℝ, B₀ ≤ B → ∀ (d : ℕ) (hd : 0 < d),
      4 * B ≤ Real.sqrt (d : ℝ) →
      ∃ R : Measure (SharedGaussianArraySpace d), IsProbabilityMeasure R ∧
      ∃ X η : SharedGaussianArraySpace d → ℕ → ℝ,
      ∃ G : SharedGaussianArraySpace d → ℤ → ℝ,
        MeasurePreserving X R (iidCoefficientMeasure ν) ∧
        MeasurePreserving η R (iidCoefficientMeasure (smallCoefficientLaw ν B)) ∧
        MeasurePreserving G R gaussianBilateralMeasure ∧
        IndepFun (fun ω => fun i => revealedCoefficient B (X ω i)) G R ∧
        MeasurePreserving (fun ω : SharedGaussianArraySpace d => ω.1) R (iidCoefficientMeasure ν) ∧
        IndepFun (fun ω : SharedGaussianArraySpace d => ω.1) η R ∧
        iIndepFun (fun k : ℕ => fun ω : SharedGaussianArraySpace d => conditionalBlockError ν B (ω.2.1 k)) R ∧
        (∀ (k : ℕ) (t : ℝ), |t| ≤ (1 / 32 : ℝ) / Real.sqrt (d : ℝ) →
          Integrable (fun ω : SharedGaussianArraySpace d => Real.exp (t * conditionalBlockError ν B (ω.2.1 k))) R ∧
          mgf (fun ω : SharedGaussianArraySpace d => conditionalBlockError ν B (ω.2.1 k)) R t ≤
            Real.exp (t ^ 2 * (A * (d : ℝ) ^ (1 - (p - 2) / 512)))) ∧
        (∀ ω, η ω = concatenateGrowingBlocks (fun _ : ℕ => hd) (fun k => (ω.2.1 k).1) ∧
          gaussianForwardCoefficients (G ω) = concatenateGrowingBlocks (fun _ : ℕ => hd) (fun k => (ω.2.1 k).2) ∧
          ∀ i, X ω i = conditionalReconstruct (truncationSet B) (ω.1 i, η ω i)) := by
  obtain ⟨B₁, A, hB₁, hA, hCouple⟩ := uniform_actual_truncated_block_coupling hp hp₁ hM hMean hSecond
  obtain ⟨B₂, hRegular⟩ := eventually_atTop.mp (eventually_truncation_mass_lower (show 0 < p by linarith) hM)
  refine ⟨max B₁ B₂, A, hB₁.trans (le_max_left _ _), hA, ?_⟩
  intro B hB d hd hSize
  have hB₁' : B₁ ≤ B := (le_max_left B₁ B₂).trans hB
  have hB₂' : B₂ ≤ B := (le_max_right B₁ B₂).trans hB
  have hMass := truncation_mass_ne_zero (hRegular B hB₂').2
  obtain ⟨P, hP, hFirst, hSecondLaw, hMgf⟩ := hCouple B hB₁' d hd hSize
  letI : IsProbabilityMeasure P := hP
  obtain ⟨R, hR, X, η, G, hX, hη, hG, hData, hRawLaw, hRawEta, hBlocks, hLaw, hIdentity⟩ :=
    shared_gaussian_array_of_finite_coupling hd hMass P hFirst hSecondLaw
  letI : IsProbabilityMeasure R := hR
  have hErrorBlocks := hBlocks.comp (fun _ : ℕ => conditionalBlockError (d := d) ν B)
    (fun _ => conditionalBlockError_measurable d ν B)
  refine ⟨R, hR, X, η, G, hX, hη, hG, hData, hRawLaw, hRawEta, hErrorBlocks, ?_, hIdentity⟩
  intro k t ht
  have hEval : Measurable (fun ω : SharedGaussianArraySpace d => ω.2.1 k) :=
    (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  have hProbe : Measurable (fun z => Real.exp (t * conditionalBlockError (d := d) ν B z)) :=
    ((conditionalBlockError_measurable d ν B).const_mul t).exp
  have hInt : Integrable (fun z => Real.exp (t * conditionalBlockError (d := d) ν B z))
      (R.map (fun ω : SharedGaussianArraySpace d => ω.2.1 k)) := by
    rw [hLaw k]
    exact (hMgf t ht).1
  refine ⟨hInt.comp_measurable hEval, ?_⟩
  have hEvalLaw : HasLaw (fun ω : SharedGaussianArraySpace d => ω.2.1 k) P R := ⟨hEval.aemeasurable, hLaw k⟩
  have hMap := hEvalLaw.integral_comp hProbe.aestronglyMeasurable
  simp only [Function.comp_apply] at hMap
  exact hMap.trans_le (hMgf t ht).2

end KacFiniteMomentLimitSet
