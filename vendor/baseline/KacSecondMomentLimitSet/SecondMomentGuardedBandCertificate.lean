import KacSecondMomentLimitSet.SecondMomentDyadicProfileCertificate
import KacSecondMomentLimitSet.ProfileBandPrefixTail
import KacSecondMomentLimitSet.DyadicUnitPrefixEnvelope

set_option autoImplicit false

open MeasureTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 8000000 in
theorem second_moment_guarded_band_certificates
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
          τ (2*profileBandNoise κ L) ρ v ∧
            DyadicUnitPrefixCertificate (fun t => if t then -1 else 1) k (profileBandStep κ L) (2*L) v := by
  let β (t : Bool) : ℝ := if t then -1 else 1
  have hβ (t : Bool) : |β t| = 1 := by cases t <;> norm_num [β]
  obtain ⟨r,hr,hr₁,hProfiles⟩ := gaussian_common_paired_robust_profile_probabilities hs hTilt hJ hJ₁ hτ hκ hκ₁
    (by norm_num : (0 : ℝ) < 1) hρ
  refine ⟨r,hr,hr₁,?_⟩
  have hTailSmall := eventually_profile_band_gaussian_tail_small (by linarith : 0 < κ) 3
  have hPrefixSmall := eventually_profile_band_prefix_tail_small hκ₁ 3
  have hRates := eventually_exp_faster_le_scaled (a := 2*r) (b := 3) (C := 1/16)
    (by linarith) (by norm_num)
  filter_upwards [hProfiles,hTailSmall,hPrefixSmall,hRates,eventually_ge_atTop (4 : ℝ)]
    with L hProfile hTail hPrefixTail hRate hL
  intro p
  let S : ℕ := profileBandStep κ L
  let R : ℝ := profileBandGuard κ L
  let η : ℝ := profileBandNoise κ L
  let ε : ℝ := (1/8)*Real.exp (-2*r*L)
  let b (k : ℕ) : ℝ := (1/2)*Real.log ((2^k : ℕ) : ℝ)+R-2
  let C : ℝ := Real.sqrt ((2^S : ℕ) : ℝ)*Real.exp (ρ-R)
  have hS : 1 ≤ S := profile_band_step_pos (by linarith : 0 ≤ L)
  have hR : 1/4 ≤ R := (by norm_num : (1/4 : ℝ) ≤ 1).trans (profile_band_guard_lower (by linarith : 0 ≤ L))
  have hη : 0 < η := profile_band_noise_pos κ L
  have hε : 0 < ε := by positivity
  have hRootQ : 0 < Real.sqrt ((2^S : ℕ) : ℝ) :=
    Real.sqrt_pos_of_pos (Nat.cast_pos.mpr (pow_pos (by norm_num : 0 < (2 : ℕ)) S))
  have hC : 0 < C := mul_pos hRootQ (Real.exp_pos _)
  let u : ℝ := min (η/(36*C)) (L/(2*Real.sqrt ((2^S : ℕ) : ℝ)))
  have hu : 0 < u := lt_min (div_pos hη (by positivity)) (div_pos (by linarith) (by positivity))
  have hUField : 36*u*C ≤ η := by
    have h := (le_div_iff₀ (show 0 < 36*C by positivity)).mp (min_le_left (η/(36*C)) (L/(2*Real.sqrt ((2^S : ℕ) : ℝ))))
    change u*(36*C) ≤ η at h
    nlinarith only [h]
  have hUPrefix : 2*u*Real.sqrt ((2^S : ℕ) : ℝ) ≤ L := by
    have h := (le_div_iff₀ (show 0 < 2*Real.sqrt ((2^S : ℕ) : ℝ) by positivity)).mp
      (min_le_right (η/(36*C)) (L/(2*Real.sqrt ((2^S : ℕ) : ℝ))))
    change u*(2*Real.sqrt ((2^S : ℕ) : ℝ)) ≤ L at h
    nlinarith only [h]
  obtain ⟨Q,hQ,hFirst,hGaussian,hNear⟩ :=
    second_moment_qualitative_signed_path_coupling hM hMean hSecond β hβ hu hε
  letI : IsProbabilityMeasure Q := hQ
  have hDegree : Tendsto (fun k : ℕ => 2^(k+S)) atTop atTop := by
    simpa only [dyadic_lag_band_degree hS] using dyadic_lag_band_degree_tendsto hS
  have hBTendsto : Tendsto b atTop atTop := by
    have h := tendsto_atTop_add_const_right _ (R-2) dyadic_lag_log_center_tendsto
    convert h using 1
    funext k
    dsimp only [b]
    ring
  have hPair := hProfile p 2 (by norm_num) b hBTendsto
  have hGauss := gaussian_dyadic_lag_band_tube_approximation β hβ hS hR (by linarith : 0 ≤ L) hρ₁
    (profile_band_step_width κ L) η
  have hPhysical := (tendsto_atTop_add_const_right _ R dyadic_lag_log_center_tendsto).eventually
    (eventually_ge_atTop (2 : ℝ))
  filter_upwards [hPair,hDegree.eventually hNear,hGauss,hPhysical] with k hPairK hCProb hGaussK hPhysicalK
  obtain ⟨A,hA,hAProb,hWitness⟩ := hPairK
  obtain ⟨E,hE,hEProb,hEGood⟩ := hGaussK
  obtain ⟨F,hF,hFProb,hFGood⟩ := gaussian_dyadic_unit_prefix_envelope β hβ k S hL
  let GBad := E ∪ F
  let CBad := signedPrefixFailure β u (2^(k+S))
  have hGBad : MeasurableSet GBad := hE.union hF
  have hCBad : MeasurableSet CBad := measurableSet_signedPrefixFailure β u (2^(k+S))
  have hGSmall : gaussianCoefficientMeasure.real GBad ≤ ε := by
    have h₁ : gaussianCoefficientMeasure.real E ≤ Real.exp (-3*L) := hEProb.trans hTail
    have h₂ : gaussianCoefficientMeasure.real F ≤ Real.exp (-3*L) := hFProb.trans hPrefixTail
    have hUnion := measureReal_union_le (μ := gaussianCoefficientMeasure) E F
    change gaussianCoefficientMeasure.real (E ∪ F) ≤ (1/8)*Real.exp (-2*r*L)
    have hRate' : Real.exp (-3*L) ≤ (1/16)*Real.exp (-2*r*L) := by simpa only [neg_mul] using hRate
    linarith only [hUnion,h₁,h₂,hRate']
  have hPrefix (ω : (ℕ → ℝ) × (ℕ → ℝ)) (hω : ω ∉ CBad) :
      ∀ j ≤ 2^(k+S), ∀ t : Bool, |kacSignedPrefixDifference ω.1 ω.2 (β t) j| ≤ u*Real.sqrt ((2^(k+S) : ℕ) : ℝ) := by
    intro j hj t
    exact (lt_of_not_ge (fun h => hω ⟨j,hj,t,h⟩)).le
  have hShift : 2+b k = (1/2)*Real.log ((2^k : ℕ) : ℝ)+R := by dsimp only [b]; ring
  have hStrip : ∀ z ∈ closedRealTube (2+b k) (2+b k+L) ρ, 0 ≤ z.re ∧ |z.im| ≤ 1/4 := by
    rw [hShift]
    exact fun z hz => lag_band_tube_strip hPhysicalK (hρ₁.trans (by norm_num)) hz
  have hCoupling : ∀ ω ∉ CBad, ∀ t : Bool, ∀ z ∈ closedRealTube (2+b k) (2+b k+L) ρ,
      ‖lagBandComplexField (signedKacCoefficients (β t) ω.1) (2^k) (dyadicLagBandLength k S) z-
        lagBandComplexField (signedKacCoefficients (β t) ω.2) (2^k) (dyadicLagBandLength k S) z‖ ≤ η := by
    intro ω hω t z hz
    have hGain := dyadic_lag_band_gain hS k (by simpa only [hShift] using hz)
    rw [dyadic_lag_band_degree hS] at hGain
    have hBound := lag_band_field_difference_of_prefix (by positivity : 0 ≤ u*Real.sqrt ((2^(k+S) : ℕ) : ℝ))
      (dyadic_lag_band_degree hS k).le (fun j hj => hPrefix ω hω j hj t) (hStrip z hz).1 (hStrip z hz).2
    have hProduct := mul_le_mul_of_nonneg_left hGain (show 0 ≤ 36*u by positivity)
    exact hBound.trans (by change 36*u*C ≤ η at hUField; nlinarith only [hProduct,hUField])
  have hTailGood : ∀ g ∉ GBad, ∀ t : Bool, ∀ z ∈ closedRealTube (2+b k) (2+b k+L) ρ,
      ‖gaussianComplexSechSeries (signedKacCoefficients (β t) g) z-
        lagBandComplexField (signedKacCoefficients (β t) g) (2^k) (dyadicLagBandLength k S) z‖ ≤ η := by
    intro g hg t z hz
    exact hEGood g (fun h => hg (Or.inl h)) t z (by simpa only [hShift] using hz)
  have hExtra : ∀ ω, ω ∉ CBad → ω.2 ∉ GBad → DyadicUnitPrefixCertificate β k S (2*L)
      (lagBandVector (2^k) (dyadicLagBandLength k S) ω.1) := by
    intro ω hω hg
    exact ⟨ω.1,rfl,dyadic_unit_prefix_transfer hu.le hUPrefix (hPrefix ω hω)
      (hFGood ω.2 (fun h => hg (Or.inr h)))⟩
  obtain ⟨B,hCompact,hB,hBProb,hCert⟩ := lag_band_profile_certificate_from_coupling hFirst hGaussian β hβ
    (2^k) (dyadicLagBandLength k S) (b := b k) (a := 2) (δ := ε) hε
    (profile_band_noise_budget κ L).le hA hGBad
    (fun g hg => gaussian_signed_profile_of_paired (hWitness g hg)) hCBad hStrip hCoupling hTailGood
    (DyadicUnitPrefixCertificate β k S (2*L)) hExtra
  refine ⟨B,hCompact,hB,?_,hCert⟩
  have hBound : (1/8 : ℝ)*Real.exp (-2*r*L) ≤ gaussianCoefficientMeasure.real A-Q.real CBad-
      gaussianCoefficientMeasure.real GBad-ε := by
    change (1/2 : ℝ)*Real.exp (-2*r*L) ≤ gaussianCoefficientMeasure.real A at hAProb
    change Q.real CBad ≤ ε at hCProb
    dsimp only [ε] at hCProb hGSmall ⊢
    linarith only [hAProb,hCProb,hGSmall]
  exact hBound.trans hBProb

end KacSecondMomentLimitSet
