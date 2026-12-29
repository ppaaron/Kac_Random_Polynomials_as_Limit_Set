import KacSecondMomentLimitSet.ReverseBandEventProbability

set_option autoImplicit false

open MeasureTheory Set Finset

namespace KacSecondMomentLimitSet

def prefixBandProfileVector (n k S i : ℕ) (v : Fin (n+1) → ℝ)
    (j : Fin (profileBandLagLength k S i)) : ℝ :=
  v ⟨n-profileBandLagIndex k S i j,Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

def prefixBandProfileEvent (n k S B : ℕ)
    (A : ∀ i : Fin B, Set (Fin (profileBandLagLength k S i.val) → ℝ)) : Set (Fin (n+1) → ℝ) :=
  {v | ∀ i : Fin B, prefixBandProfileVector n k S i.val v ∈ A i}

theorem measurable_prefixBandProfileVector (n k S i : ℕ) : Measurable (prefixBandProfileVector n k S i) :=
  measurable_pi_lambda _ (fun j => measurable_pi_apply _)

theorem measurableSet_prefixBandProfileEvent (n k S B : ℕ)
    (A : ∀ i : Fin B, Set (Fin (profileBandLagLength k S i.val) → ℝ)) (hA : ∀ i, MeasurableSet (A i)) :
    MeasurableSet (prefixBandProfileEvent n k S B A) := by
  dsimp only [prefixBandProfileEvent]
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter (fun i => (measurable_prefixBandProfileVector n k S i.val) (hA i))

theorem prefix_band_profile_preimage (n k S B : ℕ)
    (A : ∀ i : Fin B, Set (Fin (profileBandLagLength k S i.val) → ℝ)) :
    (fun ξ : ℕ → ℝ => fun j : Fin (n+1) => ξ j.val) ⁻¹' prefixBandProfileEvent n k S B A =
      {ξ | ∀ i : Fin B, reverseProfileBandVector n k S i.val ξ ∈ A i} := by
  ext ξ
  rfl

end KacSecondMomentLimitSet
