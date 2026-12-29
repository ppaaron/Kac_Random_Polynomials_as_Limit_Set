import Mathlib

set_option autoImplicit false

open Polynomial Finset Set
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace KacSecondMomentLimitSet

theorem real_polynomial_piece_assembly {ι : Type*} (B D : Finset ι) (P : ι → ℝ[X])
    {q : ℕ} (hDegree : ∀ i ∈ B, (P i).natDegree ≤ q)
    (F : ι → ℂ → ℂ) (M Y : ℂ → ℂ) (W : ι → ℂ → ℝ) (Z : Set ℂ) (η : ℝ)
    (hError : ∀ z ∈ Z, ∀ i ∈ B,
      ‖F i z - (if i ∈ D then M z * (P i).eval₂ Complex.ofRealHom (Y z) else 0)‖ ≤ W i z)
    (hWeight : ∀ z ∈ Z, (∑ i ∈ B, W i z) ≤ η) :
    ∃ S : ℝ[X], S.natDegree ≤ q ∧ ∀ z ∈ Z,
      ‖(∑ i ∈ B, F i z) - M z * S.eval₂ Complex.ofRealHom (Y z)‖ ≤ η := by
  classical
  let S : ℝ[X] := ∑ i ∈ B, if i ∈ D then P i else 0
  have hSdegree : S.natDegree ≤ q := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    split_ifs
    · exact hDegree i hi
    · simp
  refine ⟨S, hSdegree, ?_⟩
  intro z hz
  have hEval : S.eval₂ Complex.ofRealHom (Y z) =
      ∑ i ∈ B, if i ∈ D then (P i).eval₂ Complex.ofRealHom (Y z) else 0 := by
    rw [show S = ∑ i ∈ B, if i ∈ D then P i else 0 from rfl, Polynomial.eval₂_finset_sum]
    apply sum_congr rfl
    intro i hi
    split_ifs <;> simp
  have hIdentity : (∑ i ∈ B, F i z) - M z * S.eval₂ Complex.ofRealHom (Y z) =
      ∑ i ∈ B, (F i z - (if i ∈ D then M z * (P i).eval₂ Complex.ofRealHom (Y z) else 0)) := by
    rw [hEval, mul_sum, sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro i hi
    split_ifs <;> simp
  rw [hIdentity]
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun i hi => hError z hz i hi)).trans (hWeight z hz))

end KacSecondMomentLimitSet
