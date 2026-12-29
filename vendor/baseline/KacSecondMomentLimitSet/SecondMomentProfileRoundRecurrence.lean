import KacSecondMomentLimitSet.SecondMomentProfileScanRecurrence
import KacSecondMomentLimitSet.ProfileRoundLagBound

set_option autoImplicit false

open MeasureTheory Filter KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

theorem second_moment_profile_round_recurrence {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hM : FiniteSecondMoment ν) (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x^2 ∂ν) = 1)
    {c s τ κ ρ : ℝ} (hs : 0 < s) (hTilt : deriv kacPressure s = c)
    (hJ : 0 < c*s-kacPressure s) (hJ₁ : c*s-kacPressure s < 1)
    (hτ : 0 < τ) (hκ : 3/4 < κ) (hκ₁ : κ < 1) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1/16) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ L : ℝ in atTop,
      ∀ p : (j : ℕ) → Fin (profileRoundBandCount (profileBandStep κ L) (dyadicLogScale j)) → Bool,
        ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∃ᶠ j : ℕ in atTop,
          ∃ i : Fin (2^j), GuardedFreshRow ν c τ κ ρ r L
            (profileRoundFirstIndex (dyadicLogScale j))
            (profileRoundBandCount (profileBandStep κ L) (dyadicLogScale j))
            (3*2^j+i.val) (2*2^j) (p j) ξ := by
  obtain ⟨r,hr,hr₁,hRec⟩ := second_moment_profile_scan_recurrence hM hMean hSecond hs hTilt hJ hJ₁ hτ hκ hκ₁ hρ hρ₁
  refine ⟨r,hr,hr₁,?_⟩
  filter_upwards [hRec,eventually_ge_atTop (0 : ℝ)] with L hRecL hL
  have hS := profile_band_step_pos (κ := κ) hL
  exact hRecL (fun j => profileRoundFirstIndex (dyadicLogScale j))
    (fun j => profileRoundBandCount (profileBandStep κ L) (dyadicLogScale j))
    (profile_round_first_index_tendsto.comp dyadicLogScale_tendsto)
    (profile_round_last_lag_bound hS)
    ((profile_round_base_eventually (profileBandGuard κ L) 0).mono (fun _ h => h.2))

end KacSecondMomentLimitSet
