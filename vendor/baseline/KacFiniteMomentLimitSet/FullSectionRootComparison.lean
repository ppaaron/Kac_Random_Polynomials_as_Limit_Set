import KacFiniteMomentLimitSet.KacSparseRowBridge
import KacFiniteMomentLimitSet.GaussianSmallAnalyticComparison

set_option autoImplicit false

open Set KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem polynomial_count_close_of_full_section_error
    (X : ℕ → ℝ) (g : ℤ → ℝ) (n : ℕ) (σ a r ρ c κ ε T : ℝ)
    (hP : kacPolynomial (signedKacCoefficients σ (reverseKacCoefficients n X)) n ≠ 0)
    (hStrip : ∀ z ∈ closedRealTube a r ρ, 0 ≤ z.re ∧ |z.im| ≤ 1 / 4)
    (hAnalytic : AnalyticOnNhd ℂ (complexGaussianDegreeRaw n g σ) (closedRealTube a r ρ))
    (hReal : ∀ u : ℝ, complexGaussianDegreeRaw n g σ (u : ℂ) =
      (gaussianRegularProcess u (gaussianSignedBackwardCoefficients n σ g) : ℂ))
    (hError : ∀ z ∈ closedRealTube a r ρ,
      ‖fullReversedComplexSection X n σ z - complexGaussianDegreeRaw n g σ z‖ ≤ Real.exp (-c * T ^ κ))
    (hCompare : ∀ H : ℂ → ℂ, AnalyticOnNhd ℂ H (closedRealTube a r ρ) →
      (∀ z ∈ closedRealTube a r ρ, ‖H z‖ ≤ Real.exp (-c * T ^ κ)) →
      (∀ u ∈ Icc a r, (H (u : ℂ)).im = 0) →
      {u | u ∈ Icc a r ∧ gaussianRegularProcess u (gaussianSignedBackwardCoefficients n σ g) + (H (u : ℂ)).re = 0}.Finite ∧
      |({u | u ∈ Icc a r ∧ gaussianRegularProcess u (gaussianSignedBackwardCoefficients n σ g) = 0}.ncard : ℝ) -
        ({u | u ∈ Icc a r ∧ gaussianRegularProcess u (gaussianSignedBackwardCoefficients n σ g) + (H (u : ℂ)).re = 0}.ncard : ℝ)| ≤ ε * T) :
    |(realRootCount (kacPolynomial (signedKacCoefficients σ (reverseKacCoefficients n X)) n)
      (Icc (Real.tanh a) (Real.tanh r)) : ℝ) -
      (gaussianIntervalZeroCount a r (gaussianSignedBackwardCoefficients n σ g) : ℝ)| ≤ ε * T := by
  let H (z : ℂ) := fullReversedComplexSection X n σ z - complexGaussianDegreeRaw n g σ z
  have hH : AnalyticOnNhd ℂ H (closedRealTube a r ρ) := by
    intro z hz
    have hGeom := hStrip z hz
    exact (complexNormalizedSection_analytic (fun j => σ ^ j * X (n - j)) n hGeom.1 hGeom.2).sub (hAnalytic z hz)
  have hHReal : ∀ u ∈ Icc a r, (H (u : ℂ)).im = 0 := by
    intro u _hu
    dsimp only [H]
    rw [Complex.sub_im, fullReversedComplexSection_real, hReal, Complex.ofReal_im, sub_zero]
  have hResult := hCompare H hH hError hHReal
  have hEq : {u | u ∈ Icc a r ∧ gaussianRegularProcess u (gaussianSignedBackwardCoefficients n σ g) + (H (u : ℂ)).re = 0} =
      {u | u ∈ Icc a r ∧ (fullReversedComplexSection X n σ (u : ℂ)).re = 0} := by
    have hVal (u : ℝ) : gaussianRegularProcess u (gaussianSignedBackwardCoefficients n σ g) + (H (u : ℂ)).re =
        (fullReversedComplexSection X n σ (u : ℂ)).re := by
      dsimp only [H]
      rw [Complex.sub_re, hReal, Complex.ofReal_re]
      ring
    ext u
    simp only [Set.mem_setOf_eq, hVal]
  rw [hEq, fullReversedComplexSection_root_count hP] at hResult
  simpa only [gaussianIntervalZeroCount, abs_sub_comm] using hResult.2

end KacFiniteMomentLimitSet
