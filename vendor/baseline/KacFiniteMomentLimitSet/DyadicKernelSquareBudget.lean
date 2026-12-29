import KacFiniteMomentLimitSet.PhysicalDyadicBlocks

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem dyadic_kernel_square_sum {E : Type*} [NormedAddCommGroup E]
    (V : ℕ → E) (D : Finset ℕ) {ℓ : ℕ} (hD : D ⊆ physicalDyadicBlock ℓ)
    {U : ℝ} (hU : 0 ≤ U)
    (hBound : ∀ i ∈ D, Real.sqrt ((i : ℝ) + 1) * ‖V i‖ ≤ U) :
    (∑ i ∈ D, ‖V i‖ ^ 2) ≤ U ^ 2 := by
  have hTerm (i : ℕ) (hi : i ∈ D) : ‖V i‖ ^ 2 ≤ U ^ 2 * (1 / ((i : ℝ) + 1)) := by
    have hI : 0 < (i : ℝ) + 1 := by positivity
    have hSq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (hBound i hi) 2
    rw [mul_pow, Real.sq_sqrt hI.le] at hSq
    have h := (le_div_iff₀ hI).mpr (by simpa only [mul_comm] using hSq)
    simpa only [mul_one_div] using h
  calc
    _ ≤ ∑ i ∈ D, U ^ 2 * (1 / ((i : ℝ) + 1)) := Finset.sum_le_sum hTerm
    _ = U ^ 2 * ∑ i ∈ D, (1 / ((i : ℝ) + 1)) := (Finset.mul_sum _ _ _).symm
    _ ≤ U ^ 2 * 1 := mul_le_mul_of_nonneg_left (subset_physicalDyadicBlock_reciprocal_sum_le_one D hD) (sq_nonneg _)
    _ = _ := mul_one _

theorem dyadic_kernel_radius_variance_budget {E : Type*} [NormedAddCommGroup E]
    (V : ℕ → E) (D : Finset ℕ) {ℓ : ℕ} (hD : D ⊆ physicalDyadicBlock ℓ)
    {U B : ℝ} (hU : 0 ≤ U) (hB : 0 ≤ B)
    (hBound : ∀ i ∈ D, Real.sqrt ((i : ℝ) + 1) * ‖V i‖ ≤ U) :
    (∀ i ∈ D, ‖V i‖ * (B * Real.sqrt ((i : ℝ) + 1)) ≤ (B + 2) * U) ∧
    (∑ i ∈ D, 2 * ‖V i‖ ^ 2) ≤ ((B + 2) * U) ^ 2 := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have h := mul_le_mul_of_nonneg_left (hBound i hi) hB
    nlinarith only [h, hU]
  · rw [← Finset.mul_sum]
    have hSum := mul_le_mul_of_nonneg_left (dyadic_kernel_square_sum V D hD hU hBound) (by norm_num : (0 : ℝ) ≤ 2)
    apply hSum.trans
    have hLower : 2 * U ≤ (B + 2) * U := by nlinarith only [mul_nonneg hB hU]
    have hSq := pow_le_pow_left₀ (show 0 ≤ 2 * U by positivity) hLower 2
    nlinarith only [hSq, sq_nonneg U]

end KacFiniteMomentLimitSet
