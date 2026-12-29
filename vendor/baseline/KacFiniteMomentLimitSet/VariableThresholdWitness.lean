import Mathlib

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem exists_variable_capped_thresholds_with_large_sum
    {ι : Type*} [Fintype ι] {T : ℕ} (h₀ X : ι → ℕ)
    (hT : ∀ i, h₀ i ≤ T) (hX : T + (∑ i, h₀ i) ≤ ∑ i, X i) :
    ∃ z : ι → Fin (T + 1), (∀ i, z i = 0 ∨ h₀ i ≤ (z i).val) ∧
      (∀ i, (z i).val ≤ X i) ∧ T ≤ ∑ i, (z i).val := by
  classical
  let z (i : ι) : Fin (T + 1) := ⟨if h₀ i ≤ X i then min (X i) T else 0, by split <;> omega⟩
  have hz (i : ι) : z i = 0 ∨ h₀ i ≤ (z i).val := by
    by_cases hi : h₀ i ≤ X i
    · right
      simpa only [z, if_pos hi] using le_min hi (hT i)
    · left
      exact Fin.ext (by simp only [z, if_neg hi, Fin.val_zero])
  have hzX (i : ι) : (z i).val ≤ X i := by
    by_cases hi : h₀ i ≤ X i
    · simpa only [z, if_pos hi] using min_le_left (X i) T
    · simp only [z, if_neg hi]; omega
  refine ⟨z, hz, hzX, ?_⟩
  by_cases hBig : ∃ i, T ≤ X i
  · obtain ⟨i, hi⟩ := hBig
    have he : (z i).val = T := by simp only [z, if_pos ((hT i).trans hi), min_eq_right hi]
    exact he.ge.trans (Finset.single_le_sum (fun i _ => Nat.zero_le (z i).val) (Finset.mem_univ i))
  · push Not at hBig
    have hEach (i : ι) : X i ≤ (z i).val + h₀ i := by
      by_cases hi : h₀ i ≤ X i
      · simp only [z, if_pos hi, min_eq_left (hBig i).le]
        omega
      · simp only [z, if_neg hi, zero_add]
        omega
    have hSum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hEach i)
    rw [Finset.sum_add_distrib] at hSum
    omega

end KacFiniteMomentLimitSet
