import KacSecondMomentLimitSet.GuardedFreshRow
import KacSecondMomentLimitSet.SecondMomentProfileScanConstruction
import KacSecondMomentLimitSet.SupportedPositiveEventsRealization
import KacSecondMomentLimitSet.DyadicRoundCoordinates

set_option autoImplicit false

open MeasureTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 4000000 in
theorem second_moment_profile_scan_recurrence {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hM : FiniteSecondMoment ν) (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x^2 ∂ν) = 1)
    {c s τ κ ρ : ℝ} (hs : 0 < s) (hTilt : deriv kacPressure s = c)
    (hJ : 0 < c*s-kacPressure s) (hJ₁ : c*s-kacPressure s < 1)
    (hτ : 0 < τ) (hκ : 3/4 < κ) (hκ₁ : κ < 1) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1/16) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ L : ℝ in atTop,
      ∀ k B : ℕ → ℕ, Tendsto k atTop atTop →
      (∀ᶠ j : ℕ in atTop, profileBandLagStart (k j) (profileBandStep κ L) (B j) ≤ 2^j) →
      (∀ᶠ j : ℕ in atTop, 2 ≤ ((1/2)*Real.log 2)*(k j : ℝ)+profileBandGuard κ L) →
      ∀ p : (j : ℕ) → Fin (B j) → Bool,
        ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∃ᶠ j : ℕ in atTop,
          ∃ i : Fin (2^j), GuardedFreshRow ν c τ κ ρ r L (k j) (B j)
            (3*2^j+i.val) (2*2^j) (p j) ξ := by
  classical
  obtain ⟨r,hr,hr₁,hScan⟩ := second_moment_profile_scan_construction hM hMean hSecond
    hs hTilt hJ hJ₁ hτ hκ hκ₁ hρ hρ₁
  refine ⟨r,hr,hr₁,?_⟩
  filter_upwards [hScan,eventually_ge_atTop (0 : ℝ)] with L hScanL hL
  obtain ⟨δ,hδ,k₀,hEngine⟩ := hScanL
  intro k B hk hEnd hBase p
  apply supported_positive_events_realization dyadicRoundCoordinates dyadic_round_coordinates_disjoint _ hδ
  filter_upwards [hk.eventually (eventually_ge_atTop k₀),hEnd,hBase] with j hkJ hEndJ hBaseJ
  let K : ℕ := 2^j
  have hK : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero j (by norm_num))
  have hStart : 2*K ≤ 3*K := by omega
  have hFresh : profileBandLagStart (k j) (profileBandStep κ L) (B j) ≤ 3*K-2*K+1 := by
    dsimp only [K] at *
    omega
  obtain ⟨A,C,hA,hC,hProb⟩ := hEngine (k j) hkJ (3*K) (2*K) (B j) K hK hStart hFresh hEndJ hBaseJ (p j)
  let E : Set (ℕ → ℝ) := ⋃ i : Fin K, freshRowCertificateEvent (3*K+i.val) (2*K) (k j)
    (profileBandStep κ L) (B j) (freshOutsideLags (3*K+i.val) (2*K) (k j) (profileBandStep κ L) (B j)) (C i) A
  refine ⟨E,?_,hProb,?_,?_⟩
  · exact MeasurableSet.iUnion (fun i => measurableSet_freshRowCertificateEvent _ _ _ _ _ _ (hC i).2.1 A (fun l => (hA l).2.1))
  · intro ξ g hSame
    apply fresh_profile_scan_event_invariant (profile_band_step_pos hL) (3*K) (2*K) (k j) (B j) K hStart hFresh C A
    intro l hl₀ hl₁
    apply hSame l
    rw [dyadic_round_coordinates_interval]
    exact mem_Ico.mpr ⟨hl₀,hl₁⟩
  · intro ξ hξ
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hξ
    exact ⟨i,A,C i,hA,hC i,hi⟩

end KacSecondMomentLimitSet
