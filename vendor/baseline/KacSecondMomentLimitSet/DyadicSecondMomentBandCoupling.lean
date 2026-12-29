import KacSecondMomentLimitSet.SecondMomentLagBandCoupling
import KacSecondMomentLimitSet.DyadicLagBandGeometry

set_option autoImplicit false

open MeasureTheory Filter Set KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

theorem second_moment_dyadic_lag_band_coupling
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x^2 ∂ν) = 1)
    (β : Bool → ℝ) (hβ : ∀ t, |β t| = 1) {s : ℕ} (hs : 1 ≤ s)
    (R L ρ : ℝ) (hρ : ρ ≤ 1/4) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ Q : Measure ((ℕ → ℝ) × (ℕ → ℝ)), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = iidCoefficientMeasure ν ∧ Q.map Prod.snd = gaussianCoefficientMeasure ∧
      ∀ᶠ k : ℕ in atTop, ∃ E : Set ((ℕ → ℝ) × (ℕ → ℝ)), MeasurableSet E ∧ Q.real E ≤ ε ∧
        ∀ ω ∉ E, ∀ t : Bool, ∀ z ∈ closedRealTube ((1/2)*Real.log ((2^k : ℕ) : ℝ)+R)
          ((1/2)*Real.log ((2^k : ℕ) : ℝ)+R+L) ρ,
          ‖lagBandComplexField (signedKacCoefficients (β t) ω.1) (2^k) (dyadicLagBandLength k s) z-
            lagBandComplexField (signedKacCoefficients (β t) ω.2) (2^k) (dyadicLagBandLength k s) z‖ ≤ η := by
  let C : ℝ := Real.sqrt ((2^s : ℕ) : ℝ)*Real.exp (ρ-R)
  have hC : 0 < C := mul_pos (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr (pow_pos (by norm_num : 0 < (2 : ℕ)) s)))
    (Real.exp_pos _)
  apply second_moment_lag_band_coupling hM hMean hSecond β hβ (fun k => 2^k)
    (fun k => dyadicLagBandLength k s) (fun k => (1/2)*Real.log ((2^k : ℕ) : ℝ)+R)
    (fun k => (1/2)*Real.log ((2^k : ℕ) : ℝ)+R+L) hC hη hε (dyadic_lag_band_degree_tendsto hs)
  · have hTendsto := tendsto_atTop_add_const_right _ R dyadic_lag_log_center_tendsto
    have hA := hTendsto.eventually (eventually_ge_atTop (2 : ℝ))
    filter_upwards [hA] with k hk z hz
    exact lag_band_tube_strip hk hρ hz
  · exact Filter.Eventually.of_forall (fun k z hz => dyadic_lag_band_gain hs k hz)

end KacSecondMomentLimitSet
