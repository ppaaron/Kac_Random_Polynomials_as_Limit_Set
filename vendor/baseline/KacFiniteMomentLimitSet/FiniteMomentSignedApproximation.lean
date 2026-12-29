import KacFiniteMomentLimitSet.ParitySharedCoupling

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

@[reducible]
def SignedFiniteMomentSpace (d : ℕ) := ParityCouplingSpace (SharedGaussianArraySpace d)

def SignedSharedApproximation (ν : Measure ℝ) (p B A : ℝ) (d : ℕ) : Prop :=
  ∃ R : Measure (SignedFiniteMomentSpace d), IsProbabilityMeasure R ∧
    ∃ X η : SignedFiniteMomentSpace d → ℕ → ℝ,
    ∃ G : SignedFiniteMomentSpace d → ℤ → ℝ,
      MeasurePreserving X R (iidCoefficientMeasure ν) ∧
      MeasurePreserving η R (iidCoefficientMeasure (smallCoefficientLaw ν B)) ∧
      MeasurePreserving G R gaussianBilateralMeasure ∧
      IndepFun (fun ω => fun i => revealedCoefficient B (X ω i)) G R ∧
      MeasurePreserving (fun ω => fun i => (X ω i, η ω i)) R (Measure.infinitePi (fun _ : ℕ => filledPairLaw ν B)) ∧
      ∀ (N : ℕ) (u a : ℝ), 0 < u →
        R.real {ω | ∃ σ : ℝ, |σ| = 1 ∧ ∃ n, n + 1 ≤ N ∧ ∃ z : ℂ,
          0 ≤ z.re ∧ a ≤ z.re ∧ |z.im| ≤ 1 / 4 ∧ 2 * complexCouplingErrorBound A ((p - 2) / 512) B u d a <
            ‖(Complex.cosh z)⁻¹ * ∑ j ∈ Finset.range (n + 1),
              (((σ ^ j * (η ω (n - j) - truncationMean ν B - Real.sqrt (truncationVariance ν B) *
                gaussianForwardCoefficients (G ω) (n - j)) : ℝ)) : ℂ) * Complex.tanh z ^ j‖} ≤
            12 * ((N : ℝ) + 1) ^ 2 * Real.exp (-u)

theorem finite_moment_signed_shared_complex_coupling
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 < p) (hp₁ : p < 3)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1) :
    ∃ B₀ A : ℝ, 1 ≤ B₀ ∧ 0 < A ∧ ∀ B : ℝ, B₀ ≤ B → ∀ d > (0 : ℕ),
      4 * B ≤ Real.sqrt (d : ℝ) → SignedSharedApproximation ν p B A d := by
  obtain ⟨B₁, A, hB₁, hA, hLocal⟩ := finite_moment_shared_local_coupling hp hp₁ hM hMean hSecond
  obtain ⟨B₂, hMassBound⟩ := eventually_atTop.mp (eventually_truncation_mass_lower (by linarith only [hp] : 0 < p) hM)
  refine ⟨max B₁ B₂, A, hB₁.trans (le_max_left _ _), hA, ?_⟩
  intro B hB d hd hSize
  have hB₁' : B₁ ≤ B := (le_max_left B₁ B₂).trans hB
  have hB₂' : B₂ ≤ B := (le_max_right B₁ B₂).trans hB
  have hMass := truncation_mass_ne_zero (hMassBound B hB₂').2
  obtain ⟨P, hP, X, Y, G, hX, hY, hG, hData, hPair, hTail⟩ := hLocal B hB₁' d hd hSize
  letI : IsProbabilityMeasure P := hP
  exact signed_shared_coupling_of_ordinary_local hMass ((zero_lt_one.trans_le (hB₁.trans hB₁')).le) hA.le
    P Y (fun ω => gaussianForwardCoefficients (G ω)) hY (gaussianForwardCoefficients_preserving.comp hG) hTail

end KacFiniteMomentLimitSet
