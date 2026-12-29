import KacSecondMomentLimitSet.GaussianSignedBandTube
import KacSecondMomentLimitSet.DyadicLagBandGeometry

set_option autoImplicit false

open MeasureTheory Filter KacLimitSet2611 KacFiniteMomentLimitSet Set
open scoped Topology

namespace KacSecondMomentLimitSet

theorem gaussian_dyadic_lag_band_tube_approximation (β : Bool → ℝ) (hβ : ∀ t, |β t| = 1)
    {s : ℕ} (hs : 1 ≤ s) {R L ρ : ℝ} (hR : 1/4 ≤ R) (hL : 0 ≤ L) (hρ : ρ ≤ 1/16)
    (hWidth : 2*R+L ≤ ((1/2)*Real.log 2)*(s : ℝ)) (η : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧
      gaussianCoefficientMeasure.real E ≤ ((⌈L/(1/16 : ℝ)⌉₊+1 : ℕ) : ℝ)*
        (8*Real.exp (1/2 : ℝ))*Real.exp (-η/(32*Real.exp (-(R-1/4)))) ∧
      ∀ g ∉ E, ∀ t : Bool, ∀ z ∈ closedRealTube ((1/2)*Real.log ((2^k : ℕ) : ℝ)+R)
        ((1/2)*Real.log ((2^k : ℕ) : ℝ)+R+L) ρ,
        ‖gaussianComplexSechSeries (signedKacCoefficients (β t) g) z-
          lagBandComplexField (signedKacCoefficients (β t) g) (2^k) (dyadicLagBandLength k s) z‖ ≤ η := by
  have hA := (tendsto_atTop_add_const_right _ R dyadic_lag_log_center_tendsto).eventually
    (eventually_ge_atTop (2 : ℝ))
  filter_upwards [hA] with k hk
  let a : ℝ := (1/2)*Real.log ((2^k : ℕ) : ℝ)+R
  have hRight : a+L ≤ (1/2)*Real.log ((2^k+dyadicLagBandLength k s+1 : ℕ) : ℝ)-(R-1/4)-1/4 := by
    rw [dyadic_lag_band_degree hs,dyadic_lag_log_center]
    push_cast
    dsimp only [a]
    rw [dyadic_lag_log_center]
    nlinarith only [hWidth]
  have hTail := gaussian_signed_lag_band_tube_approximation β hβ
    (pow_pos (by norm_num : 0 < (2 : ℕ)) k) hk (by dsimp only [a]; linarith)
    (show 0 ≤ R-1/4 by linarith) hρ
    (show (1/2)*Real.log ((2^k : ℕ) : ℝ)+(R-1/4)+1/4 ≤ a by dsimp only [a]; linarith)
    hRight η
  simpa only [a,add_sub_cancel_left] using hTail

end KacSecondMomentLimitSet
