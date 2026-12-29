import KacFiniteMomentLimitSet.SharedArrayIntervalTail
import KacFiniteMomentLimitSet.FilledPairLaw

set_option autoImplicit false

/-! A concrete shared local coupling proved from the original finite
moment. It retains the full iid pair law and the common Gaussian array,
and controls every coefficient interval on a single probability space. -/

open MeasureTheory ProbabilityTheory Filter KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

def SharedLocalCoupling (ν : Measure ℝ) (p B A : ℝ) (d : ℕ) : Prop :=
  ∃ R : Measure (SharedGaussianArraySpace d), IsProbabilityMeasure R ∧
    ∃ X η : SharedGaussianArraySpace d → ℕ → ℝ,
    ∃ G : SharedGaussianArraySpace d → ℤ → ℝ,
      MeasurePreserving X R (iidCoefficientMeasure ν) ∧
      MeasurePreserving η R (iidCoefficientMeasure (smallCoefficientLaw ν B)) ∧
      MeasurePreserving G R gaussianBilateralMeasure ∧
      IndepFun (fun ω => fun i => revealedCoefficient B (X ω i)) G R ∧
      MeasurePreserving (fun ω => fun i => (X ω i, η ω i)) R (Measure.infinitePi (fun _ : ℕ => filledPairLaw ν B)) ∧
      ∀ (N : ℕ) (u : ℝ), 0 < u →
        R.real {ω | ∃ a ≤ N, ∃ b ≤ N, a ≤ b ∧ coefficientIntervalThreshold A ((p - 2) / 512) B u d a b <
          |∑ i ∈ Finset.Ico a b, (η ω i - truncationMean ν B - Real.sqrt (truncationVariance ν B) *
            gaussianForwardCoefficients (G ω) i)|} ≤ 6 * ((N : ℝ) + 1) ^ 2 * Real.exp (-u)

theorem finite_moment_shared_local_coupling
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 < p) (hp₁ : p < 3)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1) :
    ∃ B₀ A : ℝ, 1 ≤ B₀ ∧ 0 < A ∧ ∀ B : ℝ, B₀ ≤ B → ∀ d > (0 : ℕ),
      4 * B ≤ Real.sqrt (d : ℝ) → SharedLocalCoupling ν p B A d := by
  obtain ⟨B₁, A, hB₁, hA, hShared⟩ := shared_finite_moment_gaussian_array hp hp₁ hM hMean hSecond
  obtain ⟨B₂, hRegular⟩ := eventually_atTop.mp (eventually_truncation_variance_unit_bounds hp hM hMean hSecond)
  refine ⟨max B₁ B₂, A, hB₁.trans (le_max_left _ _), hA, ?_⟩
  intro B hB d hd hSize
  have hB₁' : B₁ ≤ B := (le_max_left B₁ B₂).trans hB
  have hB₂' : B₂ ≤ B := (le_max_right B₁ B₂).trans hB
  obtain ⟨hB₀, hMass, _, hVar⟩ := hRegular B hB₂'
  obtain ⟨R, hR, X, η, G, hX, hη, hG, hData, hRaw, hRawEta, hInd, hMgf, hIdentity⟩ :=
    hShared B hB₁' d hd hSize
  letI : IsProbabilityMeasure R := hR
  have hPairs := filled_pair_array_product_law (truncation_mass_ne_zero hMass)
    (fun ω : SharedGaussianArraySpace d => ω.1) X η hRaw hη hRawEta (fun ω i => (hIdentity ω).2.2 i)
  refine ⟨R, hR, X, η, G, hX, hη, hG, hData, hPairs.1, ?_⟩
  intro N u hu
  exact shared_array_all_coefficient_intervals_tail hd η (fun ω => gaussianForwardCoefficients (G ω))
    hη (gaussianForwardCoefficients_preserving.comp hG) (fun ω => ⟨(hIdentity ω).1, (hIdentity ω).2.1⟩)
    (zero_lt_one.trans_le hB₀) hA.le (by linarith : 0 ≤ (p - 2) / 512) hu hp.le hM hMass
    (by linarith : truncationVariance ν B ≤ 2) hInd hMgf N

end KacFiniteMomentLimitSet
