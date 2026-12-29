import KacSecondMomentLimitSet.DyadicSecondMomentBandCoupling
import KacSecondMomentLimitSet.GaussianDyadicLagBandTube
import KacSecondMomentLimitSet.GaussianPairedRobustProfiles
import KacSecondMomentLimitSet.LagBandProfileCertificate
import KacSecondMomentLimitSet.ProfileBandParameters
import KacSecondMomentLimitSet.ScaledExponentialRateGap

set_option autoImplicit false

open MeasureTheory Filter Set KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 6000000 in
theorem second_moment_dyadic_profile_certificates
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x^2 ∂ν) = 1)
    {c s τ κ ρ : ℝ} (hs : 0 < s) (hTilt : deriv kacPressure s = c)
    (hJ : 0 < c*s-kacPressure s) (hJ₁ : c*s-kacPressure s < 1)
    (hτ : 0 < τ) (hκ : 3/4 < κ) (hκ₁ : κ < 1) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1/16) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ L : ℝ in atTop, ∀ p : Bool, ∀ᶠ k : ℕ in atTop,
      ∃ B : Set (Fin (dyadicLagBandLength k (profileBandStep κ L)+1) → ℝ), IsCompact B ∧ MeasurableSet B ∧
        (1/8 : ℝ)*Real.exp (-2*r*L) ≤
          (lagBandVectorMeasure ν (2^k) (dyadicLagBandLength k (profileBandStep κ L))).real B ∧
        ∀ v ∈ B, SignedLagBandCertificate (fun t => if t then -1 else 1) (2^k)
          ((1/2)*Real.log ((2^k : ℕ) : ℝ)+profileBandGuard κ L-2) 2 L (if p then c else 0)
          τ (2*profileBandNoise κ L) ρ v := by
  let β (t : Bool) : ℝ := if t then -1 else 1
  have hβ (t : Bool) : |β t| = 1 := by cases t <;> norm_num [β]
  obtain ⟨r,hr,hr₁,hProfiles⟩ := gaussian_common_paired_robust_profile_probabilities hs hTilt hJ hJ₁ hτ hκ hκ₁
    (by norm_num : (0 : ℝ) < 1) hρ
  refine ⟨r,hr,hr₁,?_⟩
  have hTailSmall := eventually_profile_band_gaussian_tail_small (by linarith : 0 < κ) 3
  have hRates := eventually_exp_faster_le_scaled (a := 2*r) (b := 3) (C := 1/8)
    (by linarith) (by norm_num)
  filter_upwards [hProfiles,hTailSmall,hRates,eventually_ge_atTop (0 : ℝ)] with L hProfile hTail hRate hL
  intro p
  let S : ℕ := profileBandStep κ L
  let R : ℝ := profileBandGuard κ L
  let η : ℝ := profileBandNoise κ L
  let ε : ℝ := (1/8)*Real.exp (-2*r*L)
  let b (k : ℕ) : ℝ := (1/2)*Real.log ((2^k : ℕ) : ℝ)+R-2
  have hS : 1 ≤ S := profile_band_step_pos hL
  have hR : 1/4 ≤ R := (by norm_num : (1/4 : ℝ) ≤ 1).trans (profile_band_guard_lower hL)
  have hη : 0 < η := profile_band_noise_pos κ L
  have hε : 0 < ε := by positivity
  have hBTendsto : Tendsto b atTop atTop := by
    have h := tendsto_atTop_add_const_right _ (R-2) dyadic_lag_log_center_tendsto
    convert h using 1
    funext k
    dsimp only [b]
    ring
  have hPair := hProfile p 2 (by norm_num) b hBTendsto
  obtain ⟨Q,hQ,hFirst,hGaussian,hCoupling⟩ := second_moment_dyadic_lag_band_coupling hM hMean hSecond β hβ
    hS R L ρ (hρ₁.trans (by norm_num)) hη hε
  letI : IsProbabilityMeasure Q := hQ
  have hGauss := gaussian_dyadic_lag_band_tube_approximation β hβ hS hR hL hρ₁
    (profile_band_step_width κ L) η
  have hPhysical := (tendsto_atTop_add_const_right _ R dyadic_lag_log_center_tendsto).eventually
    (eventually_ge_atTop (2 : ℝ))
  filter_upwards [hPair,hCoupling,hGauss,hPhysical] with k hPairK hCoupleK hGaussK hPhysicalK
  obtain ⟨A,hA,hAProb,hWitness⟩ := hPairK
  obtain ⟨CBad,hCBad,hCProb,hCGood⟩ := hCoupleK
  obtain ⟨GBad,hGBad,hGProb,hGGood⟩ := hGaussK
  have hGSmall : gaussianCoefficientMeasure.real GBad ≤ ε :=
    hGProb.trans (hTail.trans (by simpa only [ε,neg_mul] using hRate))
  have hShift : 2+b k = (1/2)*Real.log ((2^k : ℕ) : ℝ)+R := by dsimp only [b]; ring
  have hStrip : ∀ z ∈ closedRealTube (2+b k) (2+b k+L) ρ, 0 ≤ z.re ∧ |z.im| ≤ 1/4 := by
    rw [hShift]
    exact fun z hz => lag_band_tube_strip hPhysicalK (hρ₁.trans (by norm_num)) hz
  have hCGood' : ∀ ω ∉ CBad, ∀ t : Bool, ∀ z ∈ closedRealTube (2+b k) (2+b k+L) ρ,
      ‖lagBandComplexField (signedKacCoefficients (β t) ω.1) (2^k) (dyadicLagBandLength k S) z-
        lagBandComplexField (signedKacCoefficients (β t) ω.2) (2^k) (dyadicLagBandLength k S) z‖ ≤ η := by
    simpa only [hShift] using hCGood
  have hGGood' : ∀ g ∉ GBad, ∀ t : Bool, ∀ z ∈ closedRealTube (2+b k) (2+b k+L) ρ,
      ‖gaussianComplexSechSeries (signedKacCoefficients (β t) g) z-
        lagBandComplexField (signedKacCoefficients (β t) g) (2^k) (dyadicLagBandLength k S) z‖ ≤ η := by
    simpa only [hShift] using hGGood
  obtain ⟨B,hCompact,hB,hBProb,hCert⟩ := lag_band_profile_certificate_from_coupling hFirst hGaussian β hβ
    (2^k) (dyadicLagBandLength k S) (b := b k) (a := 2) (δ := ε) hε
    (profile_band_noise_budget κ L).le hA hGBad
    (fun g hg => gaussian_signed_profile_of_paired (hWitness g hg)) hCBad hStrip hCGood' hGGood'
    (fun _ => True) (fun _ _ _ => trivial)
  refine ⟨B,hCompact,hB,?_,fun v hv => (hCert v hv).1⟩
  have hBound : (1/8 : ℝ)*Real.exp (-2*r*L) ≤ gaussianCoefficientMeasure.real A-Q.real CBad-
      gaussianCoefficientMeasure.real GBad-ε := by
    change (1/2 : ℝ)*Real.exp (-2*r*L) ≤ gaussianCoefficientMeasure.real A at hAProb
    dsimp only [ε] at hCProb hGSmall ⊢
    linarith only [hAProb,hCProb,hGSmall]
  exact hBound.trans hBProb

end KacSecondMomentLimitSet
