import KacSecondMomentLimitSet.RegularSignedRootProfile
import KacSecondMomentLimitSet.GuardedFreshRowRootProfiles
import KacSecondMomentLimitSet.FreshRoundPastRestoration
import KacSecondMomentLimitSet.ProfileRoundCoreTubes
import KacSecondMomentLimitSet.ProfileRoundGapBudget
import KacLimitSet2611.TwoSignedWindowCounts

set_option autoImplicit false

open MeasureTheory Set Finset Filter KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 4000000 in
theorem second_moment_guarded_round_counts {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hM : FiniteSecondMoment ν) (hSecond : (∫ x : ℝ, x^2 ∂ν) = 1)
    {c τ κ ρ r : ℝ} (hκ : 0 < κ) (hρ : ρ ≤ 1/16) :
    ∀ᶠ L : ℝ in atTop, ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ᶠ j : ℕ in atTop,
      ∀ n ∈ Finset.Ico (3*2^j) (4*2^j),
      ∀ p : Fin (profileRoundBandCount (profileBandStep κ L) (dyadicLogScale j)) → Bool,
      GuardedFreshRow ν c τ κ ρ r L (profileRoundFirstIndex (dyadicLogScale j))
        (profileRoundBandCount (profileBandStep κ L) (dyadicLogScale j)) n (2*2^j) p ξ →
      RegularSignedRootProfile c τ (profileRoundCoreStart (profileBandGuard κ L) (dyadicLogScale j))
        (((1/2)*Real.log 2)*(profileBandStep κ L : ℝ)) L
        (profileRoundBandCount (profileBandStep κ L) (dyadicLogScale j)) p ξ n := by
  filter_upwards [guarded_fresh_row_root_profiles (ν := ν) (c := c) (τ := τ) (r := r) hκ hρ,
    eventually_ge_atTop (0 : ℝ)] with L hRoot hL
  have hPast := second_moment_fresh_round_past_restoration hM (profile_band_noise_pos κ L) ρ
  filter_upwards [hPast,ae_iidCoefficient_exists_ne_zero_of_secondMoment hSecond] with ξ hPastξ hNonzero
  obtain ⟨j₀,hj₀⟩ := hNonzero
  have hS := profile_band_step_pos (κ := κ) hL
  filter_upwards [hPastξ,profile_round_core_tubes hL hρ,profile_round_last_lag_bound hS,
    profile_round_base_eventually (profileBandGuard κ L) 0,eventually_ge_atTop j₀] with j hPastJ hTube hEnd hBase hj
  intro n hn p hRow i
  have hn₀ := (mem_Ico.mp hn).1
  have hDegree : j₀ ≤ n := by have hPow := j.lt_two_pow_self; omega
  have hPoly (t : Bool) : kacPolynomial (signedKacCoefficients (if t then -1 else 1) (reverseKacCoefficients n ξ)) n ≠ 0 :=
    kacPolynomial_signedReverse_ne_zero hDegree hj₀ (by cases t <;> norm_num)
  have hEnd' : profileBandLagStart (profileRoundFirstIndex (dyadicLogScale j)) (profileBandStep κ L)
      (profileRoundBandCount (profileBandStep κ L) (dyadicLogScale j)) ≤ n-2*2^j+1 := by omega
  have hProfiles := hRoot _ _ n (2*2^j) hEnd' hBase.2 p ξ hRow hPoly (by
    intro l t z hz
    have hStrip := hTube l z hz
    exact hPastJ n hn (if t then -1 else 1) (by cases t <;> norm_num) z hStrip.1 hStrip.2.1 hStrip.2.2)
  have hPos := hProfiles i false
  have hNeg := hProfiles i true
  have hCenter : ((1/2)*Real.log 2)*(profileRoundFirstIndex (dyadicLogScale j)+profileBandStep κ L*i.val : ℕ)+profileBandGuard κ L =
      profileRoundCoreStart (profileBandGuard κ L) (dyadicLogScale j)+
        (((1/2)*Real.log 2)*(profileBandStep κ L : ℝ))*(i.val : ℝ) := by
    dsimp only [profileRoundCoreStart]
    push_cast
    ring
  simp only [Bool.false_eq_true,↓reduceIte,signedKacCoefficients_one_eq,signedKacCoefficients_neg_one_eq,hCenter] at hPos hNeg
  dsimp only [reversedSignedRootCount]
  constructor <;> nlinarith only [hPos.1,hPos.2,hNeg.1,hNeg.2]

end KacSecondMomentLimitSet
