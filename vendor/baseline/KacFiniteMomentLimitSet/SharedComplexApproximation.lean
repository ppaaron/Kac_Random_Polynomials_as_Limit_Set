import KacFiniteMomentLimitSet.CoupledRowComplexError
import KacFiniteMomentLimitSet.LocalSharedApproximation

set_option autoImplicit false

/-! A single exceptional event controls the coupled error on the entire
complex strip for every degree in a block. No row or point union is used. -/

open MeasureTheory ProbabilityTheory KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def complexCouplingErrorBound (A s B u : ℝ) (d : ℕ) (a : ℝ) : ℝ :=
  36 * localCouplingSlope A s u d + 18 * Real.exp (-a) * localCouplingIntercept A s B u d

theorem shared_complex_tail_of_interval_tail
    {Ω : Type*} [MeasurableSpace Ω] {R : Measure Ω} [IsProbabilityMeasure R]
    (f : Ω → ℕ → ℝ) {N d : ℕ} {A s B u a V : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : 0 ≤ u)
    (hTail : R.real {ω | ∃ l ≤ N, ∃ r ≤ N, l ≤ r ∧
      coefficientIntervalThreshold A s B u d l r < |∑ i ∈ Finset.Ico l r, f ω i|} ≤ V) :
    R.real {ω | ∃ n, n + 1 ≤ N ∧ ∃ z : ℂ, 0 ≤ z.re ∧ a ≤ z.re ∧ |z.im| ≤ 1 / 4 ∧
      complexCouplingErrorBound A s B u d a <
        ‖(Complex.cosh z)⁻¹ * ∑ j ∈ Finset.range (n + 1), (f ω (n - j) : ℂ) * Complex.tanh z ^ j‖} ≤ V := by
  apply le_trans (measureReal_mono ?_) hTail
  intro ω hBad
  by_contra hGood
  obtain ⟨n, hn, z, hx, ha, hy, hError⟩ := hBad
  have hIntervals : ∀ l ≤ N, ∀ r ≤ N, l ≤ r →
      |∑ i ∈ Finset.Ico l r, f ω i| ≤ coefficientIntervalThreshold A s B u d l r := by
    intro l hl r hr hlr
    exact le_of_not_gt (fun h => hGood ⟨l, hl, r, hr, hlr, h⟩)
  have h := coupled_row_complex_error hn hA hB hu hIntervals hx hy
  have hIntercept : 0 ≤ localCouplingIntercept A s B u d := by
    unfold localCouplingIntercept localCouplingSlope partialBlockThreshold
    positivity
  have hExp : Real.exp (-z.re) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith only [ha])
  have hBound : 36 * localCouplingSlope A s u d +
      18 * Real.exp (-z.re) * localCouplingIntercept A s B u d ≤ complexCouplingErrorBound A s B u d a := by
    unfold complexCouplingErrorBound
    gcongr
  exact (not_lt_of_ge (h.trans hBound)) hError

set_option maxHeartbeats 1000000 in
theorem finite_moment_shared_complex_coupling
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 < p) (hp₁ : p < 3)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1) :
    ∃ B₀ A : ℝ, 1 ≤ B₀ ∧ 0 < A ∧ ∀ B : ℝ, B₀ ≤ B → ∀ d > (0 : ℕ),
      4 * B ≤ Real.sqrt (d : ℝ) →
      ∃ R : Measure (SharedGaussianArraySpace d), IsProbabilityMeasure R ∧
        ∃ X η : SharedGaussianArraySpace d → ℕ → ℝ,
        ∃ G : SharedGaussianArraySpace d → ℤ → ℝ,
          MeasurePreserving X R (iidCoefficientMeasure ν) ∧
          MeasurePreserving η R (iidCoefficientMeasure (smallCoefficientLaw ν B)) ∧
          MeasurePreserving G R gaussianBilateralMeasure ∧
          IndepFun (fun ω => fun i => revealedCoefficient B (X ω i)) G R ∧
          MeasurePreserving (fun ω => fun i => (X ω i, η ω i)) R
            (Measure.infinitePi (fun _ : ℕ => filledPairLaw ν B)) ∧
          ∀ (N : ℕ) (u a : ℝ), 0 < u →
            R.real {ω | ∃ n, n + 1 ≤ N ∧ ∃ z : ℂ, 0 ≤ z.re ∧ a ≤ z.re ∧ |z.im| ≤ 1 / 4 ∧
              complexCouplingErrorBound A ((p - 2) / 512) B u d a <
                ‖(Complex.cosh z)⁻¹ * ∑ j ∈ Finset.range (n + 1),
                  ((η ω (n - j) - truncationMean ν B - Real.sqrt (truncationVariance ν B) *
                    gaussianForwardCoefficients (G ω) (n - j)) : ℂ) * Complex.tanh z ^ j‖} ≤
              6 * ((N : ℝ) + 1) ^ 2 * Real.exp (-u) := by
  obtain ⟨B₀, A, hB₀, hA, hLocal⟩ := finite_moment_shared_local_coupling hp hp₁ hM hMean hSecond
  refine ⟨B₀, A, hB₀, hA, ?_⟩
  intro B hB d hd hSize
  obtain ⟨R, hR, X, η, G, hX, hη, hG, hData, hPair, hInterval⟩ := hLocal B hB d hd hSize
  letI : IsProbabilityMeasure R := hR
  refine ⟨R, hR, X, η, G, hX, hη, hG, hData, hPair, ?_⟩
  intro N u a hu
  simpa only [Complex.ofReal_sub, Complex.ofReal_mul] using shared_complex_tail_of_interval_tail (a := a)
    (fun ω i => η ω i - truncationMean ν B - Real.sqrt (truncationVariance ν B) *
      gaussianForwardCoefficients (G ω) i) hA.le (zero_lt_one.trans_le (hB₀.trans hB)).le hu.le (hInterval N u hu)

end KacFiniteMomentLimitSet
