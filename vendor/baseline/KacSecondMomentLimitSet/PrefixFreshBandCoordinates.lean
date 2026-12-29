import KacSecondMomentLimitSet.ReverseDyadicBandCoordinates

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset KacLimitSet2611

namespace KacSecondMomentLimitSet

def prefixFreshBandDimension (n k S B : ℕ) (F : Finset (Fin B)) : Option F → Type
  | none => Fin (n+1)
  | some i => Fin (profileBandLagLength k S i.val.val)

def prefixFreshBandIndex (n h k S B : ℕ) (F : Finset (Fin B)) :
    (i : Option F) → prefixFreshBandDimension n k S B F i → ℕ
  | none,j => j.val
  | some i,j => n+h-profileBandLagIndex k S i.val.val j

theorem prefix_fresh_band_indices_injective {S : ℕ} (hS : 1 ≤ S) (n h k B : ℕ)
    (hEnd : profileBandLagStart k S B ≤ n+1) (F : Finset (Fin B))
    (hFresh : ∀ i ∈ F, profileBandLagStart k S (i.val+1) ≤ h) :
    Function.Injective (fun p : (i : Option F) × prefixFreshBandDimension n k S B F i =>
      prefixFreshBandIndex n h k S B F p.1 p.2) := by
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
          exact Fin.ext hpq
        | some j =>
          change x.val = n+h-profileBandLagIndex k S j.val.val y at hpq
          have hLag := (profile_band_lag_index_bounds hS k j.val.val y).2.trans_le (hFresh j.val j.property)
          have hx := x.isLt
          omega
      | some i =>
        cases b with
        | none =>
          change n+h-profileBandLagIndex k S i.val.val x = y.val at hpq
          have hLag := (profile_band_lag_index_bounds hS k i.val.val x).2.trans_le (hFresh i.val i.property)
          have hy := y.isLt
          omega
        | some j =>
          have hSig : (⟨i.val,x⟩ : (l : Fin B) × Fin (profileBandLagLength k S l.val)) = ⟨j.val,y⟩ :=
            reverse_profile_band_indices_injective hS (n+h) k B (by omega) hpq
          have hIndex : i = j := Subtype.ext (congrArg Sigma.fst hSig)
          subst j
          congr
          exact Fin.ext (congrArg (fun a : (l : Fin B) × Fin (profileBandLagLength k S l.val) => a.2.val) hSig)

theorem prefix_and_fresh_band_vectors_independent {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {S : ℕ} (hS : 1 ≤ S) (n h k B : ℕ) (hEnd : profileBandLagStart k S B ≤ n+1)
    (F : Finset (Fin B)) (hFresh : ∀ i ∈ F, profileBandLagStart k S (i.val+1) ≤ h) :
    iIndepFun (fun (i : Option F) (ξ : ℕ → ℝ) (j : prefixFreshBandDimension n k S B F i) =>
      ξ (prefixFreshBandIndex n h k S B F i j)) (iidCoefficientMeasure ν) :=
  iid_disjoint_index_vector_families (prefixFreshBandIndex n h k S B F)
    (prefix_fresh_band_indices_injective hS n h k B hEnd F hFresh)

end KacSecondMomentLimitSet
