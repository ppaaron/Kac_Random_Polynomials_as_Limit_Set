import KacSecondMomentLimitSet.FreshRowCertificateEvent
import KacSecondMomentLimitSet.FreshOutsideLagSet

set_option autoImplicit false

open Set Finset KacLimitSet2611

namespace KacSecondMomentLimitSet

theorem fresh_row_certificate_event_invariant {S : ℕ} (hS : 1 ≤ S) (n start k B : ℕ)
    (hStart : start ≤ n) (hEnd : profileBandLagStart k S B ≤ n-start+1)
    (J : Finset ℕ) (hJ : ∀ j ∈ J, j ≤ n-start) (C : Set (J → ℝ))
    (A : ∀ i : Fin B, Set (Fin (profileBandLagLength k S i.val) → ℝ))
    {ξ g : ℕ → ℝ} (hSame : ∀ j, start ≤ j → j ≤ n → ξ j = g j) :
    ξ ∈ freshRowCertificateEvent n start k S B J C A ↔ g ∈ freshRowCertificateEvent n start k S B J C A := by
  have hFresh := fresh_reversed_path_finite_coordinates hStart hSame
  have hOutside : finiteSetVector J (freshReversedPath n start ξ) = finiteSetVector J (freshReversedPath n start g) := by
    funext j
    exact hFresh j.val (hJ j.val j.property)
  have hBand (i : Fin B) : lagBandVector (profileBandLagStart k S i.val) (dyadicLagBandLength (k+S*i.val) S)
      (freshReversedPath n start ξ) = lagBandVector (profileBandLagStart k S i.val) (dyadicLagBandLength (k+S*i.val) S)
        (freshReversedPath n start g) := by
    funext j
    have hBound := (profile_band_lag_index_global_bounds hS k B i j).2
    exact hFresh (profileBandLagIndex k S i.val j) (by omega)
  change (_ ∈ C ∧ ∀ i : Fin B, _ ∈ A i) ↔ (_ ∈ C ∧ ∀ i : Fin B, _ ∈ A i)
  simp only [hOutside,hBand]

theorem fresh_profile_scan_event_invariant {S : ℕ} (hS : 1 ≤ S) (n start k B K : ℕ)
    (hStart : start ≤ n) (hEnd : profileBandLagStart k S B ≤ n-start+1)
    (C : ∀ j : Fin K, Set (freshOutsideLags (n+j.val) start k S B → ℝ))
    (A : ∀ i : Fin B, Set (Fin (profileBandLagLength k S i.val) → ℝ))
    {ξ g : ℕ → ℝ} (hSame : ∀ j, start ≤ j → j < n+K → ξ j = g j) :
    ξ ∈ (⋃ j : Fin K, freshRowCertificateEvent (n+j.val) start k S B (freshOutsideLags (n+j.val) start k S B) (C j) A) ↔
      g ∈ (⋃ j : Fin K, freshRowCertificateEvent (n+j.val) start k S B (freshOutsideLags (n+j.val) start k S B) (C j) A) := by
  simp only [Set.mem_iUnion]
  apply exists_congr
  intro j
  apply fresh_row_certificate_event_invariant hS (n+j.val) start k B (by omega) (by omega)
    (freshOutsideLags (n+j.val) start k S B) (fun l hl => fresh_outside_lag_degree _ _ _ _ _ hl) (C j) A
  intro l hlStart hlEnd
  exact hSame l hlStart (by have hj := j.isLt; omega)

end KacSecondMomentLimitSet
