import KacFiniteMomentLimitSet.RandomSupportSparseComparison
import KacFiniteMomentLimitSet.RetainedSupportMeasurable

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory Filter KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem actual_sparse_row_gaussian_comparison
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m n K : ℕ} (hm : 0 < m) {p σ κ c₀ ρ ε D T a b : ℝ}
    (hp : 2 < p) (hσ : |σ| = 1) (hε : 0 ≤ ε) (hT : 0 ≤ T)
    (hAt : ∀ k ≤ K, SparseGaussianUpperAt k κ c₀ ρ ε D T)
    (ha : 2 ≤ a) (hab : a ≤ b) (hLength : b - a ≤ T)
    (X : Ω → ℕ → ℝ) (hX : Measurable X)
    (G : Ω → ℤ → ℝ) (hG : MeasurePreserving G P gaussianBilateralMeasure)
    (hData : IndepFun (fun sample => fun i => revealedCoefficient ((m : ℝ) ^ (2 / (p + 2))) (X sample i)) G P) :
    ∃ E : Set Ω, MeasurableSet E ∧ P.real E ≤ 8 * Real.exp (-D * T) ∧
      ∀ sample ∉ E, (retainedSupport m p n (X sample)).card ≤ K →
      AnalyticOnNhd ℂ (analyticRowRemainder (X sample) (G sample) m p n σ) (closedRealTube a (b + 5) ρ) →
      (∀ z ∈ closedRealTube a (b + 5) ρ,
        ‖analyticRowRemainder (X sample) (G sample) m p n σ z‖ ≤ Real.exp (-c₀ * T ^ κ)) →
      (realRootCount (kacPolynomial (signedKacCoefficients σ (reverseKacCoefficients n (X sample))) n)
        (Icc (Real.tanh a) (Real.tanh b)) : ℝ) ≤
          (gaussianIntervalZeroCount a b (gaussianSignedBackwardCoefficients n σ (G sample)) : ℝ) + ε * T := by
  classical
  letI : MeasurableSpace (Finset ℕ) := ⊤
  letI : MeasurableSingletonClass (Finset ℕ) := ⟨fun _ => trivial⟩
  let support (sample : Ω) := retainedSupport m p n (X sample)
  let Y (sample : Ω) := gaussianSignedBackwardCoefficients n σ (G sample)
  have hSupport : Measurable support := (retainedSupport_measurable m p n).comp hX
  have hY : MeasurePreserving Y P gaussianCoefficientMeasure := (gaussianSignedBackwardCoefficients_preserving n hσ).comp hG
  have hInd : IndepFun support Y P := retainedSupport_independent_signed_gaussian hm hp hσ X G hData
  obtain ⟨E, hMeas, hProb, hCount⟩ := random_support_sparse_gaussian_comparison hAt ha hab hLength support hSupport Y hY hInd
  refine ⟨E, hMeas, hProb, ?_⟩
  intro sample hSample hCard hAnalytic hBound
  by_cases hZero : kacPolynomial (signedKacCoefficients σ (reverseKacCoefficients n (X sample))) n = 0
  · rw [hZero, realRootCount_zero, Nat.cast_zero]
    exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg hε hT)
  · have h := hCount sample hSample hCard (retainedSignedAmplitudes m p n σ (X sample))
      (fullReversedComplexSection (X sample) n σ) (analyticRowRemainder (X sample) (G sample) m p n σ)
      (fun u _ => fullReversedComplexSection_analytic_real (X sample) n σ u)
      (fun u _ => fullReversedComplexSection_real (X sample) n σ u)
      hAnalytic hBound (fun u _ => analyticRowRemainder_real (X sample) (G sample) m p n σ u)
      (fullReversedComplexSection_standard_sparse_representation (X sample) (G sample) m p n σ)
    have hh := h.2
    rw [fullReversedComplexSection_root_count hZero a b] at hh
    exact hh

end KacFiniteMomentLimitSet
