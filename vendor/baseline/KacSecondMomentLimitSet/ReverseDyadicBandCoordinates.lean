import KacSecondMomentLimitSet.DyadicLagCoordinates
import KacSecondMomentLimitSet.IidCoordinateReindexing

set_option autoImplicit false

open MeasureTheory ProbabilityTheory KacLimitSet2611

namespace KacSecondMomentLimitSet

def reverseProfileBandVector (n k S i : ℕ) (ξ : ℕ → ℝ) (j : Fin (profileBandLagLength k S i)) : ℝ :=
  ξ (n-profileBandLagIndex k S i j)

theorem reverse_profile_band_vector_law {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {S : ℕ} (hS : 1 ≤ S) (n k B : ℕ) (hEnd : profileBandLagStart k S B ≤ n+1) (i : Fin B) :
    (iidCoefficientMeasure ν).map (reverseProfileBandVector n k S i.val) =
      lagBandVectorMeasure ν (profileBandLagStart k S i.val) (dyadicLagBandLength (k+S*i.val) S) := by
  have hUpper := profile_band_lag_start_mono k S (show i.val+1 ≤ B by have hi := i.isLt; omega)
  have hLen := profile_band_lag_length_eq hS k i.val
  have hSmall : profileBandLagStart k S i.val+dyadicLagBandLength (k+S*i.val) S ≤ n := by
    dsimp only [profileBandLagLength] at hLen
    omega
  exact reversed_lag_band_vector_law n (profileBandLagStart k S i.val) (dyadicLagBandLength (k+S*i.val) S) hSmall

theorem reverse_profile_band_indices_injective {S : ℕ} (hS : 1 ≤ S) (n k B : ℕ)
    (hEnd : profileBandLagStart k S B ≤ n+1) :
    Function.Injective (fun p : (i : Fin B) × Fin (profileBandLagLength k S i.val) =>
      n-profileBandLagIndex k S p.1.val p.2) := by
  have hBound (p : (i : Fin B) × Fin (profileBandLagLength k S i.val)) :
      profileBandLagIndex k S p.1.val p.2 ≤ n := by
    have hUpper := (profile_band_lag_index_bounds hS k p.1.val p.2).2
    have hLast := profile_band_lag_start_mono k S (show p.1.val+1 ≤ B by have hi := p.1.isLt; omega)
    omega
  intro p q h
  change n-profileBandLagIndex k S p.1.val p.2 = n-profileBandLagIndex k S q.1.val q.2 at h
  have hLag : profileBandLagIndex k S p.1.val p.2 = profileBandLagIndex k S q.1.val q.2 := by
    have hp := hBound p
    have hq := hBound q
    omega
  have hNat : (⟨p.1.val,p.2⟩ : (i : ℕ) × Fin (profileBandLagLength k S i)) = ⟨q.1.val,q.2⟩ :=
    profile_band_lag_index_injective hS k hLag
  have hFst := congrArg Sigma.fst hNat
  have hSnd := congrArg (fun a : (i : ℕ) × Fin (profileBandLagLength k S i) => a.2.val) hNat
  have hIndex : p.1 = q.1 := Fin.ext hFst
  cases p with
  | mk i x =>
    cases q with
    | mk j y =>
      dsimp only at hIndex
      subst j
      congr
      exact Fin.ext hSnd

theorem reverse_profile_band_vectors_independent {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {S : ℕ} (hS : 1 ≤ S) (n k B : ℕ) (hEnd : profileBandLagStart k S B ≤ n+1) :
    iIndepFun (fun i : Fin B => reverseProfileBandVector n k S i.val) (iidCoefficientMeasure ν) :=
  iid_disjoint_index_vector_families (fun (i : Fin B) j => n-profileBandLagIndex k S i.val j)
    (reverse_profile_band_indices_injective hS n k B hEnd)

end KacSecondMomentLimitSet
