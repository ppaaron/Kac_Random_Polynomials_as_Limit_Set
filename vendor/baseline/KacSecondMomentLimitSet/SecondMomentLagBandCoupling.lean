import KacSecondMomentLimitSet.SecondMomentQualitativeCoupling
import KacSecondMomentLimitSet.FiniteLagBandField
import KacFiniteMomentLimitSet.RealTubeCells

set_option autoImplicit false

open MeasureTheory Filter Set KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

theorem second_moment_lag_band_coupling
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x^2 ∂ν) = 1)
    (β : Bool → ℝ) (hβ : ∀ s, |β s| = 1) (m N : ℕ → ℕ) (a b : ℕ → ℝ)
    {ρ C η ε : ℝ} (hC : 0 < C) (hη : 0 < η) (hε : 0 < ε)
    (hDegree : Tendsto (fun k => m k+N k+1) atTop atTop)
    (hStrip : ∀ᶠ k : ℕ in atTop, ∀ z ∈ closedRealTube (a k) (b k) ρ, 0 ≤ z.re ∧ |z.im| ≤ 1/4)
    (hGain : ∀ᶠ k : ℕ in atTop, ∀ z ∈ closedRealTube (a k) (b k) ρ,
      Real.sqrt ((m k+N k+1 : ℕ) : ℝ)*Real.exp (-z.re) ≤ C) :
    ∃ Q : Measure ((ℕ → ℝ) × (ℕ → ℝ)), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = iidCoefficientMeasure ν ∧ Q.map Prod.snd = gaussianCoefficientMeasure ∧
      ∀ᶠ k : ℕ in atTop, ∃ E : Set ((ℕ → ℝ) × (ℕ → ℝ)), MeasurableSet E ∧ Q.real E ≤ ε ∧
        ∀ ω ∉ E, ∀ s : Bool, ∀ z ∈ closedRealTube (a k) (b k) ρ,
          ‖lagBandComplexField (signedKacCoefficients (β s) ω.1) (m k) (N k) z-
            lagBandComplexField (signedKacCoefficients (β s) ω.2) (m k) (N k) z‖ ≤ η := by
  let u : ℝ := η/(36*C)
  have hu : 0 < u := div_pos hη (by positivity)
  obtain ⟨Q,hQ,hFirst,hGaussian,hCoupling⟩ :=
    second_moment_qualitative_signed_path_coupling hM hMean hSecond β hβ hu hε
  refine ⟨Q,hQ,hFirst,hGaussian,?_⟩
  filter_upwards [hDegree.eventually hCoupling,hStrip,hGain] with k hProb hGeom hScale
  let M : ℕ := m k+N k+1
  refine ⟨signedPrefixFailure β u M,measurableSet_signedPrefixFailure β u M,hProb,?_⟩
  intro ω hω s z hz
  have hPrefix : ∀ j ≤ M, |kacSignedPrefixDifference ω.1 ω.2 (β s) j| ≤ u*Real.sqrt (M : ℝ) := by
    intro j hj
    exact (lt_of_not_ge (fun h => hω ⟨j,hj,s,h⟩)).le
  have hBound := lag_band_field_difference_of_prefix (by positivity : 0 ≤ u*Real.sqrt (M : ℝ))
    (show m k+N k+1 ≤ M from le_rfl) hPrefix (hGeom z hz).1 (hGeom z hz).2
  have hProduct := mul_le_mul_of_nonneg_left (hScale z hz) (show 0 ≤ 36*u by positivity)
  have hValue : (36*u)*C = η := by dsimp only [u]; field_simp
  exact hBound.trans (by nlinarith only [hProduct,hValue])

end KacSecondMomentLimitSet
