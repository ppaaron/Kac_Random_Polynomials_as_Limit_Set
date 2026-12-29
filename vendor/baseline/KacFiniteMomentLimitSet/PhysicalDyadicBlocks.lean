import Mathlib

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

def physicalDyadicBlock (ℓ : ℕ) : Finset ℕ := Ico (2 ^ ℓ) (2 ^ (ℓ + 1))

theorem physicalDyadicBlock_card (ℓ : ℕ) : (physicalDyadicBlock ℓ).card = 2 ^ ℓ := by
  rw [physicalDyadicBlock, Nat.card_Ico, pow_succ]
  omega

theorem physicalDyadicBlock_disjoint (ℓ k : ℕ) (h : ℓ ≠ k) :
    Disjoint (physicalDyadicBlock ℓ) (physicalDyadicBlock k) := by
  wlog hOrder : ℓ < k generalizing ℓ k
  · exact (this k ℓ (Ne.symm h) (lt_of_le_of_ne (le_of_not_gt hOrder) (Ne.symm h))).symm
  apply Finset.disjoint_left.mpr
  intro i hiℓ hik
  have hℓ := Finset.mem_Ico.mp hiℓ
  have hk := Finset.mem_Ico.mp hik
  have hPow : 2 ^ (ℓ + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hOrder)
  omega

theorem physicalDyadicBlock_log_bounds {ℓ i : ℕ} (hi : i ∈ physicalDyadicBlock ℓ) :
    (ℓ : ℝ) * Real.log 2 ≤ Real.log ((i : ℝ) + 1) ∧
      Real.log ((i : ℝ) + 1) ≤ ((ℓ : ℝ) + 1) * Real.log 2 := by
  have hiNat := Finset.mem_Ico.mp hi
  have hLo : (2 : ℝ) ^ ℓ ≤ (i : ℝ) + 1 := by exact_mod_cast (by omega : 2 ^ ℓ ≤ i + 1)
  have hHi : (i : ℝ) + 1 ≤ (2 : ℝ) ^ (ℓ + 1) := by exact_mod_cast (by omega : i + 1 ≤ 2 ^ (ℓ + 1))
  have h₁ := Real.log_le_log (show 0 < (2 : ℝ) ^ ℓ by positivity) hLo
  have h₂ := Real.log_le_log (show 0 < (i : ℝ) + 1 by positivity) hHi
  simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one] using And.intro h₁ h₂

theorem physicalDyadicBlock_reciprocal_sum_le_one (ℓ : ℕ) :
    (∑ i ∈ physicalDyadicBlock ℓ, (1 : ℝ) / ((i : ℝ) + 1)) ≤ 1 := by
  have hPos : 0 < (2 : ℝ) ^ ℓ := by positivity
  calc
    _ ≤ ∑ _i ∈ physicalDyadicBlock ℓ, (1 : ℝ) / (2 : ℝ) ^ ℓ := by
      apply Finset.sum_le_sum
      intro i hi
      have hLo : (2 : ℝ) ^ ℓ ≤ (i : ℝ) + 1 := by
        have h := (Finset.mem_Ico.mp hi).1
        exact_mod_cast (show 2 ^ ℓ ≤ i + 1 by omega)
      exact one_div_le_one_div_of_le hPos hLo
    _ = 1 := by
      simp only [Finset.sum_const, physicalDyadicBlock_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp

theorem subset_physicalDyadicBlock_reciprocal_sum_le_one
    (D : Finset ℕ) {ℓ : ℕ} (hD : D ⊆ physicalDyadicBlock ℓ) :
    (∑ i ∈ D, (1 : ℝ) / ((i : ℝ) + 1)) ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg hD (fun _ _ _ => by positivity)).trans
    (physicalDyadicBlock_reciprocal_sum_le_one ℓ)

end KacFiniteMomentLimitSet
