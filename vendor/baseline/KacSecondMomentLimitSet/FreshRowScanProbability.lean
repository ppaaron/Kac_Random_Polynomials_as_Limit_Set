import KacSecondMomentLimitSet.FreshRowCertificateEvent
import KacSecondMomentLimitSet.CoefficientProfileScanProbability

set_option autoImplicit false

open MeasureTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 5000000 in
theorem fresh_row_profile_scan_probability_lower {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {S : ℕ} (hS : 1 ≤ S) (n start k B K : ℕ) (hK : 1 ≤ K) (hStart : start ≤ n)
    (hEnd : profileBandLagStart k S B ≤ n-start+1) (hTop : profileBandLagStart k S B ≤ K)
    (A : ∀ i : Fin B, Set (Fin (profileBandLagLength k S i.val) → ℝ)) (hA : ∀ i, MeasurableSet (A i))
    {pmin : ℝ} (hpmin : 0 < pmin) (hpOne : pmin ≤ 1) (hSlack : -Real.log pmin < (S : ℝ)*Real.log 2)
    (hBandLower : ∀ i : Fin B, pmin ≤ (lagBandVectorMeasure ν (profileBandLagStart k S i.val)
      (dyadicLagBandLength (k+S*i.val) S)).real (A i))
    (J : Fin K → Finset ℕ) (hJ : ∀ j, ∀ l ∈ J j, l < 2^k ∨ profileBandLagStart k S B ≤ l)
    (C : ∀ j, Set (J j → ℝ)) (hC : ∀ j, MeasurableSet (C j))
    (hHalf : ∀ j, (1/2 : ℝ) ≤ (finiteSetVectorMeasure ν (J j)).real (C j)) :
    let r : ℝ := (-Real.log pmin)/((S : ℝ)*Real.log 2)
    1/(4*(1+2*(1/pmin)*(1+(1-r)⁻¹))) ≤ (iidCoefficientMeasure ν).real
      (⋃ j : Fin K, freshRowCertificateEvent (n+j.val) start k S B (J j) (C j) A) := by
  apply coefficient_profile_scan_probability_lower hS n k B K hK (by omega) hTop A hA hpmin hpOne hSlack hBandLower
    (fun j => freshRowCertificateEvent (n+j.val) start k S B (J j) (C j) A)
  · intro j
    exact measurableSet_freshRowCertificateEvent (n+j.val) start k S B (J j) (hC j) A hA
  · intro j
    exact fresh_row_certificate_subset_band_event hS (n+j.val) start k B (by omega) (J j) (C j) A
  · intro j
    exact fresh_row_certificate_probability_lower hS (n+j.val) start k B (by omega) (J j) (hJ j) (hC j) (hHalf j) A hA

end KacSecondMomentLimitSet
