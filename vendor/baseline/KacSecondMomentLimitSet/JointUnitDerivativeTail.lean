import KacSecondMomentLimitSet.UnitDerivativeEnvelopeMoments

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem gaussian_joint_unit_derivative_bad_arbitrary_rate {L Λ : ℝ} (hL : 0 < L) (hΛ : 0 < Λ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (m : ℕ) (u : Fin m → ℝ),
      (∀ i, 0 < u i) → (∀ i j, L * |(i.val : ℝ) - (j.val : ℝ)| ≤ |u i - u j|) →
      gaussianCoefficientMeasure.real {sample | ∀ i, sample ∈ gaussianUnitDerivativeBad (u i) M} ≤
        2 * Real.exp (-Λ * m) := by
  obtain ⟨C, hC, hFrame⟩ := gaussian_unit_derivative_envelope_frame_bound
  let K := Real.log 2 + C * (1 + 2 / L) / 2
  have hK : 0 < K := add_pos (Real.log_pos (by norm_num)) (by positivity)
  let M := 4 * (K + Λ)
  have hM : 0 < M := by dsimp only [M]; positivity
  refine ⟨M, hM, ?_⟩
  intro m u hu hSep
  let X (sample : ℕ → ℝ) := ∑ i, gaussianUnitDerivativeEnvelope (u i) sample
  have hMoment := hFrame m u L hL hu hSep
  have hInt : Integrable (fun sample => Real.exp (1 * X sample)) gaussianCoefficientMeasure := by
    simpa only [one_mul] using hMoment.1
  have hMGF : mgf X gaussianCoefficientMeasure 1 ≤ 2 * Real.exp (K * m) := by
    simpa only [mgf, one_mul, K, X] using hMoment.2
  have hSubset : {sample | ∀ i, sample ∈ gaussianUnitDerivativeBad (u i) M} ⊆
      {sample | (M / 4) * (m : ℝ) ≤ X sample} := by
    intro sample hSample
    have hEach (i : Fin m) : M / 4 ≤ gaussianUnitDerivativeEnvelope (u i) sample :=
      gaussianUnitDerivativeBad_subset_envelope (u i) M (hSample i)
    have hSum := sum_le_sum (s := (univ : Finset (Fin m))) (fun i _ => hEach i)
    change (M / 4) * (m : ℝ) ≤ ∑ i, gaussianUnitDerivativeEnvelope (u i) sample
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using hSum
  have hTail := measure_ge_le_exp_mul_mgf (X := X) ((M / 4) * (m : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1) hInt
  calc
    _ ≤ gaussianCoefficientMeasure.real {sample | (M / 4) * (m : ℝ) ≤ X sample} := measureReal_mono hSubset
    _ ≤ Real.exp (-((M / 4) * (m : ℝ))) * mgf X gaussianCoefficientMeasure 1 := by
      simpa only [neg_one_mul] using hTail
    _ ≤ Real.exp (-((M / 4) * (m : ℝ))) * (2 * Real.exp (K * m)) :=
      mul_le_mul_of_nonneg_left hMGF (Real.exp_pos _).le
    _ = 2 * Real.exp (-Λ * m) := by
      rw [show Real.exp (-((M / 4) * (m : ℝ))) * (2 * Real.exp (K * m)) =
        2 * (Real.exp (-((M / 4) * (m : ℝ))) * Real.exp (K * m)) by ring, ← Real.exp_add]
      congr 2
      dsimp only [M]
      ring

end KacSecondMomentLimitSet
