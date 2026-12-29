import KacFiniteMomentLimitSet.ActualSparseBlockComparison
import KacFiniteMomentLimitSet.AeEventuallyFromExceptions
import KacFiniteMomentLimitSet.DyadicAnalyticScales

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory Filter KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem ae_actual_sparse_blocks_of_representation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p κ ρ : ℝ} (hp : 2 < p) (A : ℕ) (q : ℕ → ℕ) (a r : ℕ → ℝ)
    (hAt : ∀ᶠ b : ℕ in atTop, ∀ k ≤ A * q b,
      SparseGaussianUpperAt k κ 1 ρ (1 / ((q b : ℝ) + 1)) 8 (dyadicLogScale b))
    (hGeometry : ∀ᶠ b : ℕ in atTop, 2 ≤ a b ∧ a b ≤ r b ∧ r b - a b ≤ dyadicLogScale b)
    (X : Ω → ℕ → ℝ) (hX : Measurable X) (G : ℕ → Ω → ℤ → ℝ)
    (hG : ∀ b, MeasurePreserving (G b) P gaussianBilateralMeasure)
    (hData : ∀ᶠ b : ℕ in atTop, IndepFun (fun sample => fun i =>
      revealedCoefficient ((dyadicSparseScale (fun j => (q j : ℝ)) b : ℝ) ^ (2 / (p + 2))) (X sample i)) (G b) P)
    (hRepresentation : ∀ᵐ sample ∂P, ∀ᶠ b : ℕ in atTop, ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
      (retainedSupport (dyadicSparseScale (fun j => (q j : ℝ)) b) p n (X sample)).card ≤ A * q b ∧
      ∀ σ : ℝ, |σ| = 1 →
        AnalyticOnNhd ℂ (analyticRowRemainder (X sample) (G b sample) (dyadicSparseScale (fun j => (q j : ℝ)) b) p n σ)
          (closedRealTube (a b) (r b + 5) ρ) ∧
        ∀ z ∈ closedRealTube (a b) (r b + 5) ρ,
          ‖analyticRowRemainder (X sample) (G b sample) (dyadicSparseScale (fun j => (q j : ℝ)) b) p n σ z‖ ≤
            Real.exp (-dyadicLogScale b ^ κ)) :
    ∀ᵐ sample ∂P, ∀ᶠ b : ℕ in atTop, ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b), ∀ σ : ℝ, |σ| = 1 →
      (realRootCount (kacPolynomial (signedKacCoefficients σ (reverseKacCoefficients n (X sample))) n)
        (Icc (Real.tanh (a b)) (Real.tanh (r b))) : ℝ) ≤
        (gaussianIntervalZeroCount (a b) (r b) (gaussianSignedBackwardCoefficients n σ (G b sample)) : ℝ) +
          (1 / ((q b : ℝ) + 1)) * dyadicLogScale b := by
  let m (b : ℕ) := dyadicSparseScale (fun j => (q j : ℝ)) b
  let Q (b : ℕ) (sample : Ω) : Prop := ∀ n < 2 * 2 ^ b, ∀ σ : ℝ, |σ| = 1 →
    (retainedSupport (m b) p n (X sample)).card ≤ A * q b →
    AnalyticOnNhd ℂ (analyticRowRemainder (X sample) (G b sample) (m b) p n σ) (closedRealTube (a b) (r b + 5) ρ) →
    (∀ z ∈ closedRealTube (a b) (r b + 5) ρ,
      ‖analyticRowRemainder (X sample) (G b sample) (m b) p n σ z‖ ≤ Real.exp (-dyadicLogScale b ^ κ)) →
    (realRootCount (kacPolynomial (signedKacCoefficients σ (reverseKacCoefficients n (X sample))) n)
      (Icc (Real.tanh (a b)) (Real.tanh (r b))) : ℝ) ≤
      (gaussianIntervalZeroCount (a b) (r b) (gaussianSignedBackwardCoefficients n σ (G b sample)) : ℝ) +
        (1 / ((q b : ℝ) + 1)) * dyadicLogScale b
  have hExceptions : ∀ᶠ b : ℕ in atTop, ∃ E : Set Ω,
      P.real E ≤ Real.exp (-6 * dyadicLogScale b) ∧ ∀ sample ∉ E, Q b sample := by
    filter_upwards [hAt, hGeometry, hData,
      dyadicLogScale_tendsto.eventually (eventually_sparse_block_comparison_budget 6)]
      with b hAt hGeometry hData hBudget
    have hT : 0 ≤ dyadicLogScale b := by
      rw [dyadicLogScale_eq]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
    have hSize : ((2 * 2 ^ b : ℕ) : ℝ) + 1 ≤ 4 * Real.exp (dyadicLogScale b) := by
      rw [← analyticBlockSize_dyadic]
      exact analyticBlockSize_upper hT
    obtain ⟨E, _, hProb, hCount⟩ := actual_sparse_block_gaussian_comparison (N := 2 * 2 ^ b)
      (dyadicSparseScale_pos (fun j => (q j : ℝ)) b) hp
      (by positivity : (0 : ℝ) ≤ 1 / ((q b : ℝ) + 1)) hT hAt
      hGeometry.1 hGeometry.2.1 hGeometry.2.2 X hX (G b) (hG b) hData
    refine ⟨E, hProb.trans ?_, ?_⟩
    · simpa only [show (6 : ℝ) + 2 = 8 by norm_num] using hBudget (2 * 2 ^ b) hSize
    · simpa only [Q, m, one_mul, neg_mul] using hCount
  have hQ := ae_eventually_of_eventually_summable_exceptions Q
    (fun b => Real.exp (-6 * dyadicLogScale b))
    (summable_dyadicLogScale_exp (by norm_num : (0 : ℝ) < 6)) hExceptions
  filter_upwards [hQ, hRepresentation] with sample hQ hRepresentation
  filter_upwards [hQ, hRepresentation] with b hQ hRepresentation
  intro n hn σ hσ
  obtain ⟨hCard, hResidual⟩ := hRepresentation n hn
  exact hQ n (Finset.mem_Ico.mp hn).2 σ hσ hCard (hResidual σ hσ).1 (hResidual σ hσ).2

end KacFiniteMomentLimitSet
