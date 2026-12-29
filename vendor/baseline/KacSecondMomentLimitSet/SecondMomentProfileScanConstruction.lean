import KacSecondMomentLimitSet.GuardedProfileScanData

set_option autoImplicit false

open MeasureTheory Set Finset Filter KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators Topology

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 8000000 in
theorem second_moment_profile_scan_construction {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hM : FiniteSecondMoment ν) (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x^2 ∂ν) = 1)
    {c s τ κ ρ : ℝ} (hs : 0 < s) (hTilt : deriv kacPressure s = c)
    (hJ : 0 < c*s-kacPressure s) (hJ₁ : c*s-kacPressure s < 1)
    (hτ : 0 < τ) (hκ : 3/4 < κ) (hκ₁ : κ < 1) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1/16) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ L : ℝ in atTop, ∃ δ : ℝ, 0 < δ ∧ ∃ k₀ : ℕ,
      ∀ k ≥ k₀, ∀ n start B K : ℕ, 1 ≤ K → start ≤ n →
        profileBandLagStart k (profileBandStep κ L) B ≤ n-start+1 →
        profileBandLagStart k (profileBandStep κ L) B ≤ K →
        2 ≤ ((1/2)*Real.log 2)*(k : ℝ)+profileBandGuard κ L → ∀ p : Fin B → Bool,
        ∃ A : (i : Fin B) → Set (Fin (profileBandLagLength k (profileBandStep κ L) i.val) → ℝ),
        ∃ C : (j : Fin K) → Set (freshOutsideLags (n+j.val) start k (profileBandStep κ L) B → ℝ),
          (∀ i : Fin B, ProfileBandCoreCertificate ν c τ κ ρ r L (k+profileBandStep κ L*i.val) (p i) (A i)) ∧
          (∀ j : Fin K, ProfileOutsideCoreCertificate ν κ ρ L k B
            (freshOutsideLags (n+j.val) start k (profileBandStep κ L) B) (C j)) ∧
          δ ≤ (iidCoefficientMeasure ν).real (⋃ j : Fin K, freshRowCertificateEvent (n+j.val) start k
            (profileBandStep κ L) B (freshOutsideLags (n+j.val) start k (profileBandStep κ L) B) (C j) A) := by
  let β (t : Bool) : ℝ := if t then -1 else 1
  have hβ (t : Bool) : |β t| = 1 := by cases t <;> norm_num [β]
  obtain ⟨r,hr,hr₁,hBands⟩ := second_moment_guarded_band_certificates hM hMean hSecond hs hTilt hJ hJ₁ hτ hκ hκ₁ hρ hρ₁
  refine ⟨r,hr,hr₁,?_⟩
  have hOutside := second_moment_outside_scan_events hM hMean hSecond β hβ (by linarith : 0 < κ) hρ₁
  have hCost := eventually_profile_band_cost_lt_width hr₁ κ
  filter_upwards [hBands,hOutside,hCost,eventually_ge_atTop (0 : ℝ)] with L hBandsL hOutsideL hCostL hL
  let S := profileBandStep κ L
  let pmin : ℝ := profileBandProbability r L
  let v : ℝ := (-Real.log pmin)/((S : ℝ)*Real.log 2)
  let δ : ℝ := 1/(4*(1+2*(1/pmin)*(1+(1-v)⁻¹)))
  have hS : 1 ≤ S := profile_band_step_pos hL
  have hpmin : 0 < pmin := profile_band_probability_pos r L
  have hpOne : pmin ≤ 1 := by
    have hExp : Real.exp (-2*r*L) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hr.le hL])
    dsimp only [pmin,profileBandProbability]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr (by linarith)
  have hw : 0 < (S : ℝ)*Real.log 2 := mul_pos (Nat.cast_pos.mpr (by omega : 0 < S)) (Real.log_pos (by norm_num))
  have hv : v < 1 := profile_scan_exponent_lt_one hw hCostL
  have hGap : 0 < 1-v := sub_pos.mpr hv
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hAll := (Finset.eventually_all (univ : Finset Bool)).mpr (fun p hp => hBandsL p)
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp hAll
  refine ⟨δ,hδ,k₀,?_⟩
  intro k hk n start B K hK hStart hEnd hTop hBase p
  have hEach (i : Fin B) := hk₀ (k+S*i.val) (hk.trans (Nat.le_add_right _ _)) (p i) (mem_univ _)
  choose A hCompact hA hProb hCert using hEach
  have hLower (i : Fin B) : pmin ≤ (lagBandVectorMeasure ν (profileBandLagStart k S i.val)
      (dyadicLagBandLength (k+S*i.val) S)).real (A i) := by
    have h := hProb i
    change (1/8 : ℝ)*Real.exp (-2*r*L) ≤ _ at h
    dsimp only [pmin,profileBandProbability]
    convert h using 1 <;> ring
  obtain ⟨C,hC,hScan⟩ := hOutsideL n start k B K hK hStart hEnd hTop hBase A hA pmin hpmin hpOne hCostL hLower
  refine ⟨A,C,?_,hC,hScan⟩
  intro i
  exact ⟨hCompact i,hA i,hLower i,hCert i⟩

end KacSecondMomentLimitSet
