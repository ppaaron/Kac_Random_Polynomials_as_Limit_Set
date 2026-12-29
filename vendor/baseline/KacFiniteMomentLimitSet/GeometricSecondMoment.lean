import KacFiniteMomentLimitSet.GeometricResidualForm

set_option autoImplicit false

open Polynomial Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem polynomialCoefficientSquare_mul_X (k : ℕ) (P : ℝ[X]) :
    polynomialCoefficientSquare (k + 2) (P * X) = polynomialCoefficientSquare (k + 1) P := by
  simp only [polynomialCoefficientSquare, Fin.sum_univ_succ, Fin.val_zero,
    coeff_mul_X_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add, Fin.val_succ, coeff_mul_X]

theorem geometricPolynomialForm_second_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ P : ℝ[X],
      geometricPolynomialForm (k + 1) τ (P * X) ≤ C * geometricPolynomialForm k τ P := by
  obtain ⟨l, U, hl, _, hBounds⟩ := geometricPolynomialForm_uniform_bounds k
  obtain ⟨l₁, U₁, _, hU₁, hBounds₁⟩ := geometricPolynomialForm_uniform_bounds (k + 1)
  refine ⟨U₁ / l, div_pos hU₁ hl, ?_⟩
  intro τ hτ P
  have hLower := (hBounds τ hτ P).1
  have hUpper := (hBounds₁ τ hτ (P * X)).2
  rw [polynomialCoefficientSquare_mul_X] at hUpper
  have hMul := mul_le_mul_of_nonneg_left hLower (div_pos hU₁ hl).le
  have hCancel : U₁ / l * (l * polynomialCoefficientSquare (k + 1) P) =
      U₁ * polynomialCoefficientSquare (k + 1) P := by field_simp
  rw [hCancel] at hMul
  exact hUpper.trans hMul

theorem polynomial_geometric_second_moment_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 → ∀ P : ℝ[X], P.natDegree ≤ k →
      Summable (fun n : ℕ => (τ * (n : ℝ)) ^ 2 * P.eval (n : ℝ) ^ 2 * (1 - τ) ^ n) ∧
      (∑' n : ℕ, (τ * (n : ℝ)) ^ 2 * P.eval (n : ℝ) ^ 2 * (1 - τ) ^ n) ≤
        C * (∑' n : ℕ, P.eval (n : ℝ) ^ 2 * (1 - τ) ^ n) := by
  obtain ⟨C, hC, hSecond⟩ := geometricPolynomialForm_second_bound k
  refine ⟨C, hC, ?_⟩
  intro τ hτ hτ₁ P hP
  let S : ℝ[X] := P.comp (Polynomial.C τ⁻¹ * X)
  have hS : S.natDegree ≤ k := by
    have hLinear : (Polynomial.C τ⁻¹ * X : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_mul_le (p := Polynomial.C τ⁻¹) (q := X)).trans (by simp)
    exact (natDegree_comp_le).trans ((Nat.mul_le_mul hP hLinear).trans (by omega))
  have hSX : (S * X).natDegree ≤ k + 1 := natDegree_mul_le_of_le hS (by simp)
  have hEval (n : ℕ) : S.eval (τ * (n : ℝ)) = P.eval (n : ℝ) := by
    simp only [S, eval_comp, eval_mul, eval_C, eval_X]
    rw [← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul]
  have hEvalProd (n : ℕ) : (S * X).eval (τ * (n : ℝ)) ^ 2 * (1 - τ) ^ n =
      (τ * (n : ℝ)) ^ 2 * P.eval (n : ℝ) ^ 2 * (1 - τ) ^ n := by
    rw [eval_mul, eval_X, hEval, mul_pow]
    ring
  have hτ₂ : τ < 1 := by linarith only [hτ₁]
  obtain ⟨_, hBase⟩ := geometricPolynomialForm_series k hτ hτ₂ hS
  obtain ⟨hSummable, hProd⟩ := geometricPolynomialForm_series (k + 1) hτ hτ₂ hSX
  have h := hSecond τ ⟨hτ.le, hτ₁⟩ S
  simp_rw [hEval] at hBase
  simp_rw [hEvalProd] at hSummable hProd
  rw [hBase, hProd] at h
  refine ⟨hSummable, ?_⟩
  exact (mul_le_mul_iff_right₀ hτ).mp (by nlinarith only [h])

end KacFiniteMomentLimitSet
