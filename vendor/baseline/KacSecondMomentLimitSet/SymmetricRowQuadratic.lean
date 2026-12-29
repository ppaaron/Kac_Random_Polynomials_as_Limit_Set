import KacFiniteMomentLimitSet.MatrixCoercivity

set_option autoImplicit false

open Matrix Finset
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem real_symmetric_row_quadratic_bound {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (hSymm : ∀ i j, A i j = A j i) (B : ℝ)
    (hRow : ∀ i, (∑ j, |A i j|) ≤ B) (a : ι → ℝ) :
    |a ⬝ᵥ (A *ᵥ a)| ≤ B * ∑ i, a i ^ 2 := by
  have hTerm (i j : ι) :
      2 * (|a i| * |a j| * |A i j|) ≤
        a i ^ 2 * |A i j| + a j ^ 2 * |A i j| := by
    have hh : 2 * |a i| * |a j| ≤ a i ^ 2 + a j ^ 2 := by
      nlinarith only [sq_nonneg (|a i| - |a j|), sq_abs (a i), sq_abs (a j)]
    nlinarith only [mul_le_mul_of_nonneg_right hh (abs_nonneg (A i j))]
  have hBound : (∑ i, ∑ j, a i ^ 2 * |A i j|) ≤ B * ∑ i, a i ^ 2 := by
    calc
      _ = ∑ i, a i ^ 2 * ∑ j, |A i j| := by simp_rw [mul_sum]
      _ ≤ ∑ i, a i ^ 2 * B := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hRow i) (sq_nonneg _))
      _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  have hSwap : (∑ i, ∑ j, a j ^ 2 * |A i j|) = ∑ i, ∑ j, a i ^ 2 * |A i j| := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hSymm j i]
  have hDouble : 2 * (∑ i, ∑ j, |a i| * |a j| * |A i j|) ≤
      (∑ i, ∑ j, a i ^ 2 * |A i j|) + (∑ i, ∑ j, a j ^ 2 * |A i j|) := by
    simp_rw [mul_sum]
    exact (sum_le_sum (fun i _ => sum_le_sum (fun j _ => hTerm i j))).trans_eq (by simp_rw [sum_add_distrib])
  rw [hSwap] at hDouble
  have hAbs : |a ⬝ᵥ (A *ᵥ a)| ≤ ∑ i, ∑ j, |a i| * |a j| * |A i j| := by
    simp only [dotProduct, mulVec, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => ?_))
    refine (abs_sum_le_sum_abs _ _).trans_eq ?_
    apply sum_congr rfl
    intro j _
    rw [abs_mul, abs_mul]
    ring
  linarith only [hAbs, hDouble, hBound]

theorem real_hermitian_near_identity_quadratic_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (r : ℝ)
    (hRow : ∀ i, (∑ j, |A i j - (if i = j then 1 else 0)|) ≤ r) (v : ι → ℝ) :
    (1 - r) * (∑ i, v i ^ 2) ≤ v ⬝ᵥ (A *ᵥ v) := by
  have hSymm (i j : ι) : A i j = A j i := by
    simpa only [conjTranspose_apply, star_trivial] using congrFun (congrFun hA j) i
  have hBound := real_symmetric_row_quadratic_bound (A - 1)
    (fun i j => by simp only [Matrix.sub_apply, Matrix.one_apply, hSymm i j, eq_comm]) r
    (fun i => by simpa only [Matrix.sub_apply, Matrix.one_apply] using hRow i) v
  have hIdentity : v ⬝ᵥ ((A - 1) *ᵥ v) = v ⬝ᵥ (A *ᵥ v) - ∑ i, v i ^ 2 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    congr 1
    simp only [dotProduct, pow_two]
  rw [hIdentity] at hBound
  have hh := neg_abs_le (v ⬝ᵥ (A *ᵥ v) - ∑ i, v i ^ 2)
  nlinarith only [hBound, hh]

end KacSecondMomentLimitSet
