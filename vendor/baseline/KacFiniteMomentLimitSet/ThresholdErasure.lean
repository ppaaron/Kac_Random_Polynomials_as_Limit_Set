import Mathlib

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem threshold_erasure_retains_mass
    {ι : Type*} [Fintype ι] {C : ℕ} (z : ι → Fin (C + 1))
    (p : ι → Prop) [DecidablePred p] {U B : ℝ}
    (hTotal : U + B ≤ ∑ i, ((z i).val : ℝ))
    (hBad : (∑ i ∈ (Finset.univ : Finset ι).filter (fun i => ¬p i), ((z i).val : ℝ)) ≤ B) :
    ∃ w : ι → Fin (C + 1),
      (∀ i, w i = 0 ∨ w i = z i) ∧ (∀ i, (w i).val ≤ (z i).val) ∧
      (∀ i, 0 < (w i).val → p i) ∧ U ≤ ∑ i, ((w i).val : ℝ) := by
  classical
  let w (i : ι) : Fin (C + 1) := if p i then z i else 0
  have hTerm (i : ι) : ((w i).val : ℝ) = if p i then ((z i).val : ℝ) else 0 := by
    by_cases hi : p i
    · simp only [w, if_pos hi]
    · simp only [w, if_neg hi, Fin.val_zero, Nat.cast_zero]
  have hSum : (∑ i, ((w i).val : ℝ)) +
      (∑ i ∈ (Finset.univ : Finset ι).filter (fun i => ¬p i), ((z i).val : ℝ)) = ∑ i, ((z i).val : ℝ) := by
    have hW : (∑ i, ((w i).val : ℝ)) = ∑ i ∈ (Finset.univ : Finset ι).filter p, ((z i).val : ℝ) := by
      simp_rw [hTerm]
      rw [Finset.sum_filter]
    rw [hW]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ p (fun i => ((z i).val : ℝ))
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : p i
    · exact Or.inr (if_pos hi)
    · exact Or.inl (if_neg hi)
  · intro i
    by_cases hi : p i
    · simp only [w, if_pos hi, le_refl]
    · simp only [w, if_neg hi, Fin.val_zero]
      omega
  · intro i hPos
    by_contra hi
    simp only [w, if_neg hi, Fin.val_zero] at hPos
    omega
  · linarith only [hTotal, hBad, hSum]

end KacFiniteMomentLimitSet
