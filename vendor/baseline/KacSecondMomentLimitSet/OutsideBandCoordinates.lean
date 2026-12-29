import KacSecondMomentLimitSet.DyadicLagCoordinates
import KacSecondMomentLimitSet.IidCoordinateReindexing
import KacSecondMomentLimitSet.FiniteCoordinateEvents

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset KacLimitSet2611

namespace KacSecondMomentLimitSet

def outsideBandDimension (k S B : ℕ) (J : Finset ℕ) : Option (Fin B) → Type
  | none => J
  | some i => Fin (profileBandLagLength k S i.val)

def outsideBandIndex (k S B : ℕ) (J : Finset ℕ) :
    (i : Option (Fin B)) → outsideBandDimension k S B J i → ℕ
  | none,j => j.val
  | some i,j => profileBandLagIndex k S i.val j

theorem profile_band_lag_index_global_bounds {S : ℕ} (hS : 1 ≤ S) (k B : ℕ)
    (i : Fin B) (j : Fin (profileBandLagLength k S i.val)) :
    2^k ≤ profileBandLagIndex k S i.val j ∧ profileBandLagIndex k S i.val j < profileBandLagStart k S B := by
  have hLocal := profile_band_lag_index_bounds hS k i.val j
  have hLow : profileBandLagStart k S 0 ≤ profileBandLagStart k S i.val := profile_band_lag_start_mono k S (Nat.zero_le _)
  have hHigh := profile_band_lag_start_mono k S (show i.val+1 ≤ B by have hi := i.isLt; omega)
  simp only [profileBandLagStart,Nat.mul_zero,Nat.add_zero] at hLow
  exact ⟨hLow.trans hLocal.1,hLocal.2.trans_le hHigh⟩

theorem outside_band_indices_injective {S : ℕ} (hS : 1 ≤ S) (k B : ℕ) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, j < 2^k ∨ profileBandLagStart k S B ≤ j) :
    Function.Injective (fun p : (i : Option (Fin B)) × outsideBandDimension k S B J i =>
      outsideBandIndex k S B J p.1 p.2) := by
  intro p q hpq
  cases p with
  | mk a x =>
    cases q with
    | mk b y =>
      cases a with
      | none =>
        cases b with
        | none =>
          change x.val = y.val at hpq
          congr
          exact Subtype.ext hpq
        | some j =>
          change x.val = profileBandLagIndex k S j.val y at hpq
          have hBounds := profile_band_lag_index_global_bounds hS k B j y
          have hOutside := hJ x.val x.property
          omega
      | some i =>
        cases b with
        | none =>
          change profileBandLagIndex k S i.val x = y.val at hpq
          have hBounds := profile_band_lag_index_global_bounds hS k B i x
          have hOutside := hJ y.val y.property
          omega
        | some j =>
          have hNat : (⟨i.val,x⟩ : (l : ℕ) × Fin (profileBandLagLength k S l)) = ⟨j.val,y⟩ :=
            profile_band_lag_index_injective hS k hpq
          have hIndex : i = j := Fin.ext (congrArg Sigma.fst hNat)
          subst j
          congr
          exact Fin.ext (congrArg (fun a : (l : ℕ) × Fin (profileBandLagLength k S l) => a.2.val) hNat)

theorem outside_and_band_vectors_independent {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {S : ℕ} (hS : 1 ≤ S) (k B : ℕ) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, j < 2^k ∨ profileBandLagStart k S B ≤ j) :
    iIndepFun (fun (i : Option (Fin B)) (ξ : ℕ → ℝ) (j : outsideBandDimension k S B J i) =>
      ξ (outsideBandIndex k S B J i j)) (iidCoefficientMeasure ν) :=
  iid_disjoint_index_vector_families (outsideBandIndex k S B J) (outside_band_indices_injective hS k B J hJ)

end KacSecondMomentLimitSet
