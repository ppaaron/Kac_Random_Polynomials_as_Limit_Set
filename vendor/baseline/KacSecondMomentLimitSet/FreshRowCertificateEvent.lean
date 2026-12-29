import KacSecondMomentLimitSet.FreshReversedPath
import KacSecondMomentLimitSet.OutsideBandEventProbability
import KacSecondMomentLimitSet.ReverseBandEventProbability

set_option autoImplicit false

open MeasureTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

def freshRowCertificateEvent (n start k S B : ℕ) (J : Finset ℕ) (C : Set (J → ℝ))
    (A : ∀ i : Fin B, Set (Fin (profileBandLagLength k S i.val) → ℝ)) : Set (ℕ → ℝ) :=
  freshReversedPath n start ⁻¹' ((finiteSetVector J ⁻¹' C) ∩
    {ξ | ∀ i : Fin B, lagBandVector (profileBandLagStart k S i.val) (dyadicLagBandLength (k+S*i.val) S) ξ ∈ A i})

theorem measurableSet_freshRowCertificateEvent (n start k S B : ℕ) (J : Finset ℕ)
    {C : Set (J → ℝ)} (hC : MeasurableSet C)
    (A : ∀ i : Fin B, Set (Fin (profileBandLagLength k S i.val) → ℝ)) (hA : ∀ i, MeasurableSet (A i)) :
    MeasurableSet (freshRowCertificateEvent n start k S B J C A) := by
  have hBand : MeasurableSet {ξ : ℕ → ℝ | ∀ i : Fin B,
      lagBandVector (profileBandLagStart k S i.val) (dyadicLagBandLength (k+S*i.val) S) ξ ∈ A i} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter (fun i => (continuous_lagBandVector _ _).measurable (hA i))
  have hFresh : Measurable (freshReversedPath n start) := measurable_pi_lambda _ (fun j => measurable_pi_apply _)
  exact hFresh (((continuous_finiteSetVector J).measurable hC).inter hBand)

theorem fresh_row_certificate_probability_lower {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {S : ℕ} (hS : 1 ≤ S) (n start k B : ℕ) (hStart : start ≤ n) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, j < 2^k ∨ profileBandLagStart k S B ≤ j)
    {C : Set (J → ℝ)} (hC : MeasurableSet C) (hHalf : (1/2 : ℝ) ≤ (finiteSetVectorMeasure ν J).real C)
    (A : ∀ i : Fin B, Set (Fin (profileBandLagLength k S i.val) → ℝ)) (hA : ∀ i, MeasurableSet (A i)) :
    (∏ i : Fin B, (lagBandVectorMeasure ν (profileBandLagStart k S i.val)
      (dyadicLagBandLength (k+S*i.val) S)).real (A i))/2 ≤
        (iidCoefficientMeasure ν).real (freshRowCertificateEvent n start k S B J C A) := by
  have hBand : MeasurableSet {ξ : ℕ → ℝ | ∀ i : Fin B,
      lagBandVector (profileBandLagStart k S i.val) (dyadicLagBandLength (k+S*i.val) S) ξ ∈ A i} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter (fun i => (continuous_lagBandVector _ _).measurable (hA i))
  have hEvent := ((continuous_finiteSetVector J).measurable hC).inter hBand
  rw [freshRowCertificateEvent,(fresh_reversed_path_preserving (ν := ν) hStart).measureReal_preimage hEvent.nullMeasurableSet]
  exact outside_and_band_event_probability_lower hS k B J hJ hC hHalf A hA

theorem fresh_row_band_vector_agreement {S : ℕ} (hS : 1 ≤ S) (n start k B : ℕ)
    (hEnd : profileBandLagStart k S B ≤ n-start+1) (ξ : ℕ → ℝ) (i : Fin B) :
    lagBandVector (profileBandLagStart k S i.val) (dyadicLagBandLength (k+S*i.val) S)
      (freshReversedPath n start ξ) = reverseProfileBandVector n k S i.val ξ := by
  funext j
  have hBound := (profile_band_lag_index_global_bounds hS k B i j).2
  have hj : profileBandLagIndex k S i.val j ≤ n-start := by omega
  exact fresh_reversed_path_initial n start ξ hj

theorem fresh_row_certificate_subset_band_event {S : ℕ} (hS : 1 ≤ S) (n start k B : ℕ)
    (hEnd : profileBandLagStart k S B ≤ n-start+1) (J : Finset ℕ) (C : Set (J → ℝ))
    (A : ∀ i : Fin B, Set (Fin (profileBandLagLength k S i.val) → ℝ)) :
    freshRowCertificateEvent n start k S B J C A ⊆
      {ξ | ∀ i : Fin B, reverseProfileBandVector n k S i.val ξ ∈ A i} := by
  intro ξ hξ i
  have hBand := hξ.2 i
  rwa [fresh_row_band_vector_agreement hS n start k B hEnd ξ i] at hBand

end KacSecondMomentLimitSet
