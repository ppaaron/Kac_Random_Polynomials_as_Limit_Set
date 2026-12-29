import Mathlib

set_option autoImplicit false

open Polynomial Finset Set
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def polynomialSamplingNode (k : ℕ) (i : Fin k) : ℝ := 1 / 2 + (i.val : ℝ) / (2 * (k : ℝ))

theorem polynomialSamplingNode_injective (k : ℕ) : Function.Injective (polynomialSamplingNode k) := by
  intro i j hij
  have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
  have hD : 2 * (k : ℝ) ≠ 0 := by positivity
  have hDiv : (i.val : ℝ) / (2 * (k : ℝ)) = (j.val : ℝ) / (2 * (k : ℝ)) := by
    unfold polynomialSamplingNode at hij
    linarith only [hij]
  have hCast := (div_left_inj' hD).mp hDiv
  apply Fin.ext
  exact_mod_cast hCast

theorem polynomialSamplingNode_mem (k : ℕ) (i : Fin k) : polynomialSamplingNode k i ∈ Set.Icc (1 / 2) 1 := by
  have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
  have hD : 0 < 2 * (k : ℝ) := by positivity
  have hi : (i.val : ℝ) ≤ k := by exact_mod_cast i.isLt.le
  have hLower : 0 ≤ (i.val : ℝ) / (2 * (k : ℝ)) := div_nonneg (Nat.cast_nonneg _) hD.le
  have hUpper : (i.val : ℝ) / (2 * (k : ℝ)) ≤ 1 / 2 := (div_le_iff₀ hD).mpr (by linarith only [hi])
  unfold polynomialSamplingNode
  constructor <;> linarith only [hLower, hUpper]

noncomputable def polynomialSamplingConstant (k : ℕ) : ℝ :=
  ∑ j : Fin k, ∑ i : Fin k, |(Lagrange.basis univ (polynomialSamplingNode k) i).coeff j.val|

theorem polynomialSamplingConstant_nonneg (k : ℕ) : 0 ≤ polynomialSamplingConstant k :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))

theorem polynomial_sampling_coefficient_bound (k : ℕ) (P : ℝ[X]) {M : ℝ}
    (hDegree : P.degree < k) (hValues : ∀ i : Fin k, |P.eval (polynomialSamplingNode k i)| ≤ M) :
    (∑ j : Fin k, |P.coeff j.val|) ≤ M * polynomialSamplingConstant k := by
  classical
  have hInjective : Set.InjOn (polynomialSamplingNode k) (↑(univ : Finset (Fin k))) :=
    (polynomialSamplingNode_injective k).injOn
  have hEq : P = Lagrange.interpolate univ (polynomialSamplingNode k) (fun i => P.eval (polynomialSamplingNode k i)) :=
    Lagrange.eq_interpolate hInjective (by simpa only [card_univ, Fintype.card_fin] using hDegree)
  have hCoeff (j : Fin k) : |P.coeff j.val| ≤ M * (∑ i : Fin k, |(Lagrange.basis univ (polynomialSamplingNode k) i).coeff j.val|) := by
    conv_lhs => rw [hEq, Lagrange.interpolate_apply, Polynomial.finset_sum_coeff]
    simp only [coeff_C_mul]
    calc
      _ ≤ ∑ i : Fin k, |P.eval (polynomialSamplingNode k i) * (Lagrange.basis univ (polynomialSamplingNode k) i).coeff j.val| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin k, M * |(Lagrange.basis univ (polynomialSamplingNode k) i).coeff j.val| := by
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hValues i) (abs_nonneg _)
      _ = _ := (mul_sum _ _ _).symm
  calc
    _ ≤ ∑ j : Fin k, M * (∑ i : Fin k, |(Lagrange.basis univ (polynomialSamplingNode k) i).coeff j.val|) :=
      sum_le_sum (fun j _ => hCoeff j)
    _ = _ := (mul_sum _ _ _).symm

end KacFiniteMomentLimitSet
