import KacFiniteMomentLimitSet.PolynomialProductNorm

set_option autoImplicit false

open Polynomial Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def geometricPolynomialForm (k : ℕ) (τ : ℝ) (P : ℝ[X]) : ℝ :=
  geometricMomentForm (k + 1) τ (fun i => P.coeff i.val)

theorem geometricPolynomialForm_uniform_bounds (k : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ τ ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ P : ℝ[X],
      c * polynomialCoefficientSquare (k + 1) P ≤ geometricPolynomialForm k τ P ∧
      geometricPolynomialForm k τ P ≤ C * polynomialCoefficientSquare (k + 1) P := by
  obtain ⟨c, C, hc, hC, hBounds⟩ := geometricMomentForm_uniform_bounds (k + 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨c, C, hc, hC, fun τ hτ P => hBounds τ hτ (WithLp.toLp 2 (fun i => P.coeff i.val))⟩

theorem polynomialCoefficientSquare_X_sub_C (a : ℝ) :
    polynomialCoefficientSquare 2 (X - C a) = a ^ 2 + 1 := by
  simp [polynomialCoefficientSquare, Fin.sum_univ_two]

theorem geometricPolynomialForm_linear_residual_lower (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ τ ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ P : ℝ[X], P.natDegree ≤ k → ∀ a : ℝ,
      c * geometricPolynomialForm k τ P ≤ geometricPolynomialForm (k + 1) τ (P * (X - C a)) := by
  obtain ⟨l, U, hl, hU, hBounds⟩ := geometricPolynomialForm_uniform_bounds k
  obtain ⟨l₁, U₁, hl₁, _, hBounds₁⟩ := geometricPolynomialForm_uniform_bounds (k + 1)
  obtain ⟨d, hd, hProduct⟩ := polynomial_product_square_lower k
  refine ⟨l₁ * d / U, div_pos (mul_pos hl₁ hd) hU, ?_⟩
  intro τ hτ P hP a
  have hQ : (X - C a : ℝ[X]).natDegree ≤ 1 := natDegree_X_sub_C_le a
  have hProd := hProduct P (X - C a) hP hQ
  rw [polynomialCoefficientSquare_X_sub_C] at hProd
  have hNorm : 0 ≤ polynomialCoefficientSquare (k + 1) P := sum_nonneg (fun _ _ => sq_nonneg _)
  have hProd₁ : d * polynomialCoefficientSquare (k + 1) P ≤
      polynomialCoefficientSquare (k + 2) (P * (X - C a)) := by
    nlinarith only [hProd, sq_nonneg a, mul_nonneg hd.le hNorm]
  have hLower := (hBounds₁ τ hτ (P * (X - C a))).1
  have hUpper := (hBounds τ hτ P).2
  have hScale := mul_le_mul_of_nonneg_left hUpper (div_pos (mul_pos hl₁ hd) hU).le
  have hCancel : l₁ * d / U * (U * polynomialCoefficientSquare (k + 1) P) =
      l₁ * (d * polynomialCoefficientSquare (k + 1) P) := by field_simp
  rw [hCancel] at hScale
  exact hScale.trans ((mul_le_mul_of_nonneg_left hProd₁ hl₁.le).trans hLower)

theorem geometricPolynomialForm_series (k : ℕ) {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ < 1)
    {P : ℝ[X]} (hP : P.natDegree ≤ k) :
    Summable (fun n : ℕ => P.eval (τ * (n : ℝ)) ^ 2 * (1 - τ) ^ n) ∧
      geometricPolynomialForm k τ P = τ * (∑' n : ℕ, P.eval (τ * (n : ℝ)) ^ 2 * (1 - τ) ^ n) := by
  have hPoint (n : ℕ) : (∑ i : Fin (k + 1), P.coeff i.val * (τ * (n : ℝ)) ^ i.val) = P.eval (τ * (n : ℝ)) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => P.coeff i * (τ * (n : ℝ)) ^ i) (k + 1)]
    exact (eval_eq_sum_range' (Nat.lt_succ_of_le hP) _).symm
  have h := geometricMomentForm_series (k + 1) hτ hτ₁ (fun i => P.coeff i.val)
  simpa only [geometricPolynomialForm, hPoint] using h

theorem polynomial_geometric_residual_lower (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 → ∀ P : ℝ[X], P.natDegree ≤ k → ∀ a : ℝ,
      Summable (fun n : ℕ => (τ * (n : ℝ) - a) ^ 2 * P.eval (n : ℝ) ^ 2 * (1 - τ) ^ n) ∧
      c * (∑' n : ℕ, P.eval (n : ℝ) ^ 2 * (1 - τ) ^ n) ≤
        ∑' n : ℕ, (τ * (n : ℝ) - a) ^ 2 * P.eval (n : ℝ) ^ 2 * (1 - τ) ^ n := by
  obtain ⟨c, hc, hResidual⟩ := geometricPolynomialForm_linear_residual_lower k
  refine ⟨c, hc, ?_⟩
  intro τ hτ hτ₁ P hP a
  let S : ℝ[X] := P.comp (C τ⁻¹ * X)
  have hS : S.natDegree ≤ k := by
    have hLinear : (C τ⁻¹ * X : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_mul_le (p := C τ⁻¹) (q := X)).trans (by simp)
    exact (natDegree_comp_le).trans ((Nat.mul_le_mul hP hLinear).trans (by omega))
  have hSP : (S * (X - C a)).natDegree ≤ k + 1 :=
    natDegree_mul_le_of_le hS (natDegree_X_sub_C_le a)
  have hEval (n : ℕ) : S.eval (τ * (n : ℝ)) = P.eval (n : ℝ) := by
    simp only [S, eval_comp, eval_mul, eval_C, eval_X]
    rw [← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul]
  have hEvalProd (n : ℕ) : (S * (X - C a)).eval (τ * (n : ℝ)) ^ 2 * (1 - τ) ^ n =
      (τ * (n : ℝ) - a) ^ 2 * P.eval (n : ℝ) ^ 2 * (1 - τ) ^ n := by
    rw [eval_mul, eval_sub, eval_X, eval_C, hEval, mul_pow]
    ring
  have hτ₂ : τ < 1 := by linarith only [hτ₁]
  obtain ⟨_, hBase⟩ := geometricPolynomialForm_series k hτ hτ₂ hS
  obtain ⟨hSummable, hProd⟩ := geometricPolynomialForm_series (k + 1) hτ hτ₂ hSP
  have h := hResidual τ ⟨hτ.le, hτ₁⟩ S hS a
  simp_rw [hEval] at hBase
  simp_rw [hEvalProd] at hSummable hProd
  rw [hBase, hProd] at h
  refine ⟨hSummable, ?_⟩
  exact (mul_le_mul_iff_right₀ hτ).mp (by nlinarith only [h])

end KacFiniteMomentLimitSet
