import KacSecondMomentLimitSet.SecondMomentOutsideCoordinateCertificate
import KacSecondMomentLimitSet.FreshRowScanProbability
import KacSecondMomentLimitSet.FreshOutsideLagSet

set_option autoImplicit false

open MeasureTheory Set Finset Filter KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators Topology

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 6000000 in
theorem second_moment_outside_scan_events {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hM : FiniteSecondMoment ν) (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x^2 ∂ν) = 1)
    (β : Bool → ℝ) (hβ : ∀ t, |β t| = 1) {κ ρ : ℝ} (hκ : 0 < κ) (hρ : ρ ≤ 1/16) :
    ∀ᶠ L : ℝ in atTop, ∀ n start k B K : ℕ, 1 ≤ K → start ≤ n →
      profileBandLagStart k (profileBandStep κ L) B ≤ n-start+1 →
      profileBandLagStart k (profileBandStep κ L) B ≤ K →
      2 ≤ ((1/2)*Real.log 2)*(k : ℝ)+profileBandGuard κ L →
      ∀ A : (i : Fin B) → Set (Fin (profileBandLagLength k (profileBandStep κ L) i.val) → ℝ),
      (∀ i, MeasurableSet (A i)) → ∀ pmin : ℝ, 0 < pmin → pmin ≤ 1 →
      -Real.log pmin < (profileBandStep κ L : ℝ)*Real.log 2 →
      (∀ i : Fin B, pmin ≤ (lagBandVectorMeasure ν (profileBandLagStart k (profileBandStep κ L) i.val)
        (dyadicLagBandLength (k+profileBandStep κ L*i.val) (profileBandStep κ L))).real (A i)) →
      ∃ C : (j : Fin K) → Set (freshOutsideLags (n+j.val) start k (profileBandStep κ L) B → ℝ),
        (∀ j, IsCompact (C j) ∧ MeasurableSet (C j) ∧
          (1/2 : ℝ) ≤ (finiteSetVectorMeasure ν (freshOutsideLags (n+j.val) start k (profileBandStep κ L) B)).real (C j) ∧
          ∀ ξ : ℕ → ℝ, finiteSetVector (freshOutsideLags (n+j.val) start k (profileBandStep κ L) B) ξ ∈ C j →
            ∀ i : Fin B, ∀ t : Bool, ∀ z ∈ closedRealTube
              (((1/2)*Real.log 2)*(k+profileBandStep κ L*i.val : ℕ)+profileBandGuard κ L)
              (((1/2)*Real.log 2)*(k+profileBandStep κ L*i.val : ℕ)+profileBandGuard κ L+L) ρ,
              ‖finiteIidKacField (freshOutsideLags (n+j.val) start k (profileBandStep κ L) B) (β t) ξ z‖ ≤ profileBandNoise κ L/2) ∧
        let r : ℝ := (-Real.log pmin)/((profileBandStep κ L : ℝ)*Real.log 2)
        1/(4*(1+2*(1/pmin)*(1+(1-r)⁻¹))) ≤ (iidCoefficientMeasure ν).real
          (⋃ j : Fin K, freshRowCertificateEvent (n+j.val) start k (profileBandStep κ L) B
            (freshOutsideLags (n+j.val) start k (profileBandStep κ L) B) (C j) A) := by
  have hOutside := second_moment_outside_coordinate_certificates hM hMean hSecond β hβ hκ hρ
  filter_upwards [hOutside,eventually_ge_atTop (0 : ℝ)] with L hOutsideL hL
  intro n start k B K hK hStart hEnd hTop hBase A hA pmin hpmin hpOne hSlack hLower
  let S := profileBandStep κ L
  let J (j : Fin K) := freshOutsideLags (n+j.val) start k S B
  have hJ (j : Fin K) (l : ℕ) (hl : l ∈ J j) : l < 2^k ∨ profileBandLagStart k S B ≤ l :=
    fresh_outside_lag_sides (n+j.val) start k S B hl
  have hEach (j : Fin K) := hOutsideL k B (J j) (hJ j) hBase
  choose C hCompact hC hHalf hGood using hEach
  refine ⟨C,fun j => ⟨hCompact j,hC j,hHalf j,hGood j⟩,?_⟩
  exact fresh_row_profile_scan_probability_lower (profile_band_step_pos hL) n start k B K hK hStart
    hEnd hTop A hA hpmin hpOne hSlack hLower J hJ C hC hHalf

end KacSecondMomentLimitSet
