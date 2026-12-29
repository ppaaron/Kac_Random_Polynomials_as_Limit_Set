import KacSecondMomentLimitSet.GuardedProfileScanData
import KacSecondMomentLimitSet.FreshRowEventSupport

set_option autoImplicit false

open MeasureTheory Set KacLimitSet2611 KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

def GuardedFreshRow (ν : Measure ℝ) (c τ κ ρ r L : ℝ) (k B n start : ℕ)
    (p : Fin B → Bool) (ξ : ℕ → ℝ) : Prop :=
  ∃ A : (i : Fin B) → Set (Fin (profileBandLagLength k (profileBandStep κ L) i.val) → ℝ),
  ∃ C : Set (freshOutsideLags n start k (profileBandStep κ L) B → ℝ),
    (∀ i : Fin B, ProfileBandCoreCertificate ν c τ κ ρ r L (k+profileBandStep κ L*i.val) (p i) (A i)) ∧
    ProfileOutsideCoreCertificate ν κ ρ L k B (freshOutsideLags n start k (profileBandStep κ L) B) C ∧
    ξ ∈ freshRowCertificateEvent n start k (profileBandStep κ L) B
      (freshOutsideLags n start k (profileBandStep κ L) B) C A

end KacSecondMomentLimitSet
