import Mathlib

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem finite_exponential_threshold_sum_le {A : ℝ} (hA : 0 < A) (T : ℕ) :
    (∑ j : Fin (T + 1), Real.exp (-(A * (j.val : ℝ)))) ≤ (1 - Real.exp (-A))⁻¹ := by
  let r := Real.exp (-A)
  have hr : 0 < r := Real.exp_pos _
  have hrOne : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hA)
  have hTerm (j : Fin (T + 1)) : Real.exp (-(A * (j.val : ℝ))) = r ^ j.val := by
    dsimp only [r]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [hTerm]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => r ^ j) (T + 1)]
  rw [show (1 - Real.exp (-A))⁻¹ = 1 / (1 - r) by simp only [one_div, r]]
  apply (le_div_iff₀ (sub_pos.mpr hrOne)).mpr
  rw [geom_sum_mul_neg]
  linarith only [pow_nonneg hr.le (T + 1)]

theorem finite_exponential_threshold_assignment_sum_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ℝ} (hA : 0 < A) (T : ℕ) :
    (∑ z : ι → Fin (T + 1), Real.exp (-(A * ∑ i, ((z i).val : ℝ)))) ≤
      ((1 - Real.exp (-A))⁻¹) ^ Fintype.card ι := by
  have hTerm (z : ι → Fin (T + 1)) : Real.exp (-(A * ∑ i, ((z i).val : ℝ))) =
      ∏ i, Real.exp (-(A * ((z i).val : ℝ))) := by
    rw [← Real.exp_sum]
    congr 1
    simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]
  simp_rw [hTerm]
  rw [← Fintype.prod_sum (fun (_ : ι) (j : Fin (T + 1)) => Real.exp (-(A * (j.val : ℝ))))]
  calc
    _ ≤ ∏ _i : ι, (1 - Real.exp (-A))⁻¹ := Finset.prod_le_prod
      (fun _ _ => Finset.sum_nonneg (fun j _ => (Real.exp_pos _).le))
      (fun _ _ => finite_exponential_threshold_sum_le hA T)
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ]

end KacFiniteMomentLimitSet
