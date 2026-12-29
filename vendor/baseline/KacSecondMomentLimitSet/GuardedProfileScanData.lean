import KacSecondMomentLimitSet.SecondMomentGuardedBandCertificate
import KacSecondMomentLimitSet.SecondMomentOutsideScanEvents
import KacSecondMomentLimitSet.ProfileBandAsymptotics

set_option autoImplicit false

open MeasureTheory Set Finset KacLimitSet2611 KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

def ProfileBandCoreCertificate (ν : Measure ℝ) (c τ κ ρ r L : ℝ) (k : ℕ) (p : Bool)
    (A : Set (Fin (dyadicLagBandLength k (profileBandStep κ L)+1) → ℝ)) : Prop :=
  IsCompact A ∧ MeasurableSet A ∧ profileBandProbability r L ≤
    (lagBandVectorMeasure ν (2^k) (dyadicLagBandLength k (profileBandStep κ L))).real A ∧
    ∀ v ∈ A, SignedLagBandCertificate (fun t => if t then -1 else 1) (2^k)
      ((1/2)*Real.log ((2^k : ℕ) : ℝ)+profileBandGuard κ L-2) 2 L (if p then c else 0)
      τ (2*profileBandNoise κ L) ρ v ∧
        DyadicUnitPrefixCertificate (fun t => if t then -1 else 1) k (profileBandStep κ L) (2*L) v

def ProfileOutsideCoreCertificate (ν : Measure ℝ) (κ ρ L : ℝ) (k B : ℕ) (J : Finset ℕ)
    (C : Set (J → ℝ)) : Prop :=
  IsCompact C ∧ MeasurableSet C ∧ (1/2 : ℝ) ≤ (finiteSetVectorMeasure ν J).real C ∧
    ∀ ξ : ℕ → ℝ, finiteSetVector J ξ ∈ C → ∀ i : Fin B, ∀ t : Bool,
      ∀ z ∈ closedRealTube (((1/2)*Real.log 2)*(k+profileBandStep κ L*i.val : ℕ)+profileBandGuard κ L)
        (((1/2)*Real.log 2)*(k+profileBandStep κ L*i.val : ℕ)+profileBandGuard κ L+L) ρ,
        ‖finiteIidKacField J (if t then -1 else 1) ξ z‖ ≤ profileBandNoise κ L/2

end KacSecondMomentLimitSet
