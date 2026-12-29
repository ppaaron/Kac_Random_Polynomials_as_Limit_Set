import KacSecondMomentLimitSet.GuardedFreshRow
import KacSecondMomentLimitSet.ProfileBandOtherField
import KacSecondMomentLimitSet.FiniteFieldBandDecomposition

set_option autoImplicit false

open MeasureTheory Set Finset Filter KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem fresh_finite_field_interval_decomposition {S : ℕ} (hS : 1 ≤ S) (n start k B : ℕ)
    (hEnd : profileBandLagStart k S B ≤ n-start+1) (σ : ℝ) (ξ : ℕ → ℝ) (z : ℂ) :
    finiteIidKacField (range (n-start+1)) σ ξ z =
      finiteIidKacField (freshOutsideLags n start k S B) σ ξ z+
        lagBandIntervalField (signedKacCoefficients σ ξ) (2^k) (profileBandLagStart k S B) z := by
  have hDisj : Disjoint (freshOutsideLags n start k S B) (Finset.Ico (2^k) (profileBandLagStart k S B)) := by
    apply Finset.disjoint_left.mpr
    intro j hj hBand
    exact (mem_sdiff.mp hj).2 hBand
  rw [←fresh_lag_partition n start k S B hEnd,finite_iid_kac_field_union _ _ hDisj,finite_iid_kac_field_interval]

set_option maxHeartbeats 4000000 in
theorem guarded_fresh_row_approximation {ν : Measure ℝ} {c τ κ ρ r : ℝ}
    (hκ : 0 < κ) (hρ : ρ ≤ 1/16) :
    ∀ᶠ L : ℝ in atTop, ∀ k B n start : ℕ,
      profileBandLagStart k (profileBandStep κ L) B ≤ n-start+1 →
      2 ≤ ((1/2)*Real.log 2)*(k : ℝ)+profileBandGuard κ L →
      ∀ p : Fin B → Bool, ∀ ξ : ℕ → ℝ,
      GuardedFreshRow ν c τ κ ρ r L k B n start p ξ →
      ∀ i : Fin B, ∀ t : Bool,
      ∀ z ∈ closedRealTube (((1/2)*Real.log 2)*(k+profileBandStep κ L*i.val : ℕ)+profileBandGuard κ L)
        (((1/2)*Real.log 2)*(k+profileBandStep κ L*i.val : ℕ)+profileBandGuard κ L+L) ρ,
        ‖finiteIidKacField (range (n-start+1)) (if t then -1 else 1) (freshReversedPath n start ξ) z-
          lagBandComplexField (signedKacCoefficients (if t then -1 else 1) (freshReversedPath n start ξ))
            (profileBandLagStart k (profileBandStep κ L) i.val)
            (dyadicLagBandLength (k+profileBandStep κ L*i.val) (profileBandStep κ L)) z‖ ≤ profileBandNoise κ L := by
  let C : ℝ := (144*Real.exp 2)*(1+2/((1/2)*Real.log 2))
  filter_upwards [eventually_profile_band_leakage_small hκ (2*C) ρ,eventually_ge_atTop (0 : ℝ)] with L hLeak hL
  intro k B n start hEnd hBase p ξ hRow i t z hz
  obtain ⟨A,D,hA,hD,hMem⟩ := hRow
  let g := freshReversedPath n start ξ
  have hS := profile_band_step_pos (κ := κ) hL
  have hPrefixEach (l : Fin B) : DyadicUnitPrefixCertificate (fun t => if t then -1 else 1)
      (k+profileBandStep κ L*l.val) (profileBandStep κ L) (2*L)
      (lagBandVector (2^(k+profileBandStep κ L*l.val)) (dyadicLagBandLength (k+profileBandStep κ L*l.val) (profileBandStep κ L)) g) :=
    ((hA l).2.2.2 _ (hMem.2 l)).2
  have hPrefix := dyadic_tiled_prefix_certificates hS hPrefixEach
  have hOther := profile_band_other_field_bound hS i (by positivity : 0 ≤ 2*L) hBase
    (hρ.trans (by norm_num)) (profile_band_step_width κ L)
    (fun j hj n hn => hPrefix j hj t n hn) hz
  have hOtherSmall : ‖lagBandIntervalField (signedKacCoefficients (if t then -1 else 1) g)
      (2^k) (profileBandLagStart k (profileBandStep κ L) B) z-
      lagBandComplexField (signedKacCoefficients (if t then -1 else 1) g)
        (profileBandLagStart k (profileBandStep κ L) i.val)
        (dyadicLagBandLength (k+profileBandStep κ L*i.val) (profileBandStep κ L)) z‖ ≤ profileBandNoise κ L/2 := by
    dsimp only [C] at hLeak
    nlinarith only [hOther,hLeak]
  have hOutside := hD.2.2.2 g hMem.1 i t z hz
  rw [fresh_finite_field_interval_decomposition hS n start k B hEnd]
  calc
    _ = ‖finiteIidKacField (freshOutsideLags n start k (profileBandStep κ L) B) (if t then -1 else 1) g z+
      (lagBandIntervalField (signedKacCoefficients (if t then -1 else 1) g) (2^k) (profileBandLagStart k (profileBandStep κ L) B) z-
        lagBandComplexField (signedKacCoefficients (if t then -1 else 1) g)
          (profileBandLagStart k (profileBandStep κ L) i.val)
          (dyadicLagBandLength (k+profileBandStep κ L*i.val) (profileBandStep κ L)) z)‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (by linarith only [hOutside,hOtherSmall])

end KacSecondMomentLimitSet
