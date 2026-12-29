import KacSecondMomentLimitSet.SecondMomentOutsideCoreFamily
import KacSecondMomentLimitSet.ProfileBandOutsideBudget
import KacSecondMomentLimitSet.FiniteIidFieldCompactCertificate

set_option autoImplicit false

open MeasureTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 4000000 in
theorem second_moment_outside_coordinate_certificates {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hM : FiniteSecondMoment ν) (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x^2 ∂ν) = 1)
    (β : Bool → ℝ) (hβ : ∀ t, |β t| = 1) {κ ρ : ℝ} (hκ : 0 < κ) (hρ : ρ ≤ 1/16) :
    ∀ᶠ L : ℝ in atTop, ∀ k B : ℕ, ∀ J : Finset ℕ,
      (∀ j ∈ J, j < 2^k ∨ 2^(k+profileBandStep κ L*B) ≤ j) →
      2 ≤ ((1/2)*Real.log 2)*(k : ℝ)+profileBandGuard κ L →
      ∃ C : Set (J → ℝ), IsCompact C ∧ MeasurableSet C ∧ (1/2 : ℝ) ≤ (finiteSetVectorMeasure ν J).real C ∧
        ∀ ξ : ℕ → ℝ, finiteSetVector J ξ ∈ C → ∀ i : Fin B, ∀ t : Bool,
          ∀ z ∈ closedRealTube (((1/2)*Real.log 2)*(k+profileBandStep κ L*i.val : ℕ)+profileBandGuard κ L)
            (((1/2)*Real.log 2)*(k+profileBandStep κ L*i.val : ℕ)+profileBandGuard κ L+L) ρ,
            ‖finiteIidKacField J (β t) ξ z‖ ≤ profileBandNoise κ L/2 := by
  have hBudget := eventually_profile_band_outside_budget_small hκ (by norm_num : (0 : ℝ) < 1/16)
  filter_upwards [hBudget,eventually_ge_atTop (1 : ℝ)] with L hBudgetL hL
  intro k B J hJ hBase
  let S := profileBandStep κ L
  let R := profileBandGuard κ L
  let η := profileBandNoise κ L/2
  have hR : 1 ≤ R := profile_band_guard_lower (zero_le_one.trans hL)
  have hWidth := profile_band_step_width κ L
  have hStep : 1 ≤ ((1/2)*Real.log 2)*(S : ℝ) := by
    change 2*R+L ≤ ((1/2)*Real.log 2)*(S : ℝ) at hWidth
    linarith only [hR,hL,hWidth]
  obtain ⟨E,hE,hProb,hGood⟩ := second_moment_outside_core_family hM hMean hSecond J k S B hJ β hβ
    hBase (by linarith : 1/4 ≤ R) (zero_le_one.trans hL) hρ (half_pos (profile_band_noise_pos κ L))
    hWidth hStep
  have hSmall : (iidCoefficientMeasure ν).real E ≤ 1/4 := by
    have hProb' : (iidCoefficientMeasure ν).real E ≤ 4*(640*((⌈L/(1/16 : ℝ)⌉₊+1 : ℕ) : ℝ)*
        Real.exp (-2*(profileBandGuard κ L-1/4))/(profileBandNoise κ L)^2) := by
      convert hProb using 1 <;> dsimp only [η,R] <;> ring
    linarith only [hProb',hBudgetL]
  let Good (F : ℝ → ℂ → ℂ) : Prop := ∀ i : Fin B, ∀ t : Bool,
    ∀ z ∈ closedRealTube (((1/2)*Real.log 2)*(k+S*i.val : ℕ)+R)
      (((1/2)*Real.log 2)*(k+S*i.val : ℕ)+R+L) ρ, ‖F (β t) z‖ ≤ η
  obtain ⟨C,hCompact,hC,hCProb,hCert⟩ := finite_iid_field_compact_good_probability J hE hSmall
    (by norm_num : (0 : ℝ) < 1/4) Good hGood
  exact ⟨C,hCompact,hC,by norm_num at hCProb ⊢; linarith,hCert⟩

end KacSecondMomentLimitSet
