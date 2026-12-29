import Mathlib

set_option autoImplicit false

open Finset
open scoped RealInnerProductSpace

namespace KacFiniteMomentLimitSet

theorem finite_gram_row_schur_bound {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ι → E) (B : ℝ) (hRow : ∀ i, (∑ j, |⟪v i, v j⟫|) ≤ B) (a : ι → ℝ) :
    ‖∑ i, a i • v i‖ ^ 2 ≤ B * ∑ i, a i ^ 2 := by
  have hTerm (i j : ι) :
      2 * (a i * a j * ⟪v i, v j⟫) ≤
        a i ^ 2 * |⟪v i, v j⟫| + a j ^ 2 * |⟪v i, v j⟫| := by
    have hAbs : a i * a j * ⟪v i, v j⟫ ≤ |a i| * |a j| * |⟪v i, v j⟫| := by
      simpa only [abs_mul] using le_abs_self (a i * a j * ⟪v i, v j⟫)
    have hSq : 2 * |a i| * |a j| ≤ a i ^ 2 + a j ^ 2 := by
      nlinarith only [sq_nonneg (|a i| - |a j|), sq_abs (a i), sq_abs (a j)]
    have hMul := mul_le_mul_of_nonneg_right hSq (abs_nonneg ⟪v i, v j⟫)
    nlinarith only [hAbs, hMul]
  have hExpansion : ‖∑ i, a i • v i‖ ^ 2 = ∑ i, ∑ j, a i * a j * ⟪v i, v j⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have hBound : (∑ i, ∑ j, a i ^ 2 * |⟪v i, v j⟫|) ≤ B * ∑ i, a i ^ 2 := by
    calc
      _ = ∑ i, a i ^ 2 * ∑ j, |⟪v i, v j⟫| := by simp_rw [mul_sum]
      _ ≤ ∑ i, a i ^ 2 * B := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hRow i) (sq_nonneg _))
      _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  have hSwap : (∑ i, ∑ j, a j ^ 2 * |⟪v i, v j⟫|) = ∑ i, ∑ j, a i ^ 2 * |⟪v i, v j⟫| := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [real_inner_comm (v j) (v i)]
  have hDouble :
      2 * ‖∑ i, a i • v i‖ ^ 2 ≤
        (∑ i, ∑ j, a i ^ 2 * |⟪v i, v j⟫|) + (∑ i, ∑ j, a j ^ 2 * |⟪v i, v j⟫|) := by
    rw [hExpansion]
    simp_rw [mul_sum]
    calc
      _ ≤ ∑ i, ∑ j, (a i ^ 2 * |⟪v i, v j⟫| + a j ^ 2 * |⟪v i, v j⟫|) :=
        sum_le_sum (fun i _ => sum_le_sum (fun j _ => hTerm i j))
      _ = _ := by simp_rw [sum_add_distrib]
  rw [hSwap] at hDouble
  linarith only [hDouble, hBound]

end KacFiniteMomentLimitSet
