import KacFiniteMomentLimitSet.FilteredVarianceGeometry

set_option autoImplicit false

open Polynomial Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def polynomialScaleSquare (k : ℕ) (P : ℝ[X]) (m : ℝ) : ℝ :=
  ∑ i : Fin (k + 1), (P.coeff i.val * m ^ i.val) ^ 2

theorem polynomialScaleSquare_nonneg (k : ℕ) (P : ℝ[X]) (m : ℝ) :
    0 ≤ polynomialScaleSquare k P m := sum_nonneg (fun _ _ => sq_nonneg _)

theorem polynomialScaleSquare_positive (k : ℕ) {P : ℝ[X]} (hP : P ≠ 0)
    (hDegree : P.natDegree ≤ k) {m : ℝ} (hm : 0 < m) : 0 < polynomialScaleSquare k P m := by
  classical
  have hCoeff : P.coeff P.natDegree ≠ 0 := by
    exact leadingCoeff_ne_zero.mpr hP
  apply sum_pos' (fun _ _ => sq_nonneg _)
  exact ⟨⟨P.natDegree, Nat.lt_succ_of_le hDegree⟩, mem_univ _,
    sq_pos_of_ne_zero (mul_ne_zero hCoeff (pow_ne_zero _ hm.ne'))⟩

theorem polynomialScaleSquare_dilation (k : ℕ) (P : ℝ[X]) {m M A : ℝ}
    (hm : 0 ≤ m) (hM : 0 ≤ M) (hA : 1 ≤ A) (hScale : m ≤ A * M) :
    polynomialScaleSquare k P m ≤ A ^ (2 * k) * polynomialScaleSquare k P M := by
  unfold polynomialScaleSquare
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have hPow : m ^ i.val ≤ A ^ i.val * M ^ i.val := by
    simpa only [mul_pow] using pow_le_pow_left₀ hm hScale i.val
  have hBound : (A ^ i.val) ^ 2 ≤ A ^ (2 * k) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hA (by omega)
  have hSq := pow_le_pow_left₀ (pow_nonneg hm i.val) hPow 2
  rw [mul_pow] at hSq
  have hTerm := mul_le_mul_of_nonneg_left hSq (sq_nonneg (P.coeff i.val))
  have hLarge := mul_le_mul_of_nonneg_right hBound
    (mul_nonneg (sq_nonneg (P.coeff i.val)) (sq_nonneg (M ^ i.val)))
  rw [mul_pow, mul_pow]
  nlinarith only [hTerm, hLarge]

noncomputable def polynomialGeometricSquare (P : ℝ[X]) (r : ℝ) : ℝ :=
  ∑' n : ℕ, P.eval (n : ℝ) ^ 2 * r ^ n

theorem polynomial_geometric_scale_norm (k : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m : ℝ, 2 ≤ m → ∀ P : ℝ[X], P.natDegree ≤ k →
      Summable (fun n : ℕ => P.eval (n : ℝ) ^ 2 * (1 - m⁻¹) ^ n) ∧
      c * m * polynomialScaleSquare k P m ≤ polynomialGeometricSquare P (1 - m⁻¹) ∧
      polynomialGeometricSquare P (1 - m⁻¹) ≤ C * m * polynomialScaleSquare k P m := by
  obtain ⟨c, C, hc, hC, hBounds⟩ := polynomial_geometric_square_norm k
  refine ⟨c, C, hc, hC, ?_⟩
  intro m hm P hP
  have hm₀ : 0 < m := by linarith only [hm]
  have hτ : 0 < m⁻¹ := inv_pos.mpr hm₀
  have hτ₁ : m⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact (div_le_iff₀ hm₀).mpr (by linarith only [hm])
  obtain ⟨hSum, hL, hU⟩ := hBounds m⁻¹ hτ hτ₁ P hP
  have hCoeff (i : Fin (k + 1)) : P.coeff i.val / (m⁻¹) ^ i.val = P.coeff i.val * m ^ i.val := by
    rw [inv_pow, div_inv_eq_mul]
  simp_rw [hCoeff] at hL hU
  change c * polynomialScaleSquare k P m ≤ m⁻¹ * polynomialGeometricSquare P (1 - m⁻¹) at hL
  change m⁻¹ * polynomialGeometricSquare P (1 - m⁻¹) ≤ C * polynomialScaleSquare k P m at hU
  have hCancel : m * (m⁻¹ * polynomialGeometricSquare P (1 - m⁻¹)) = polynomialGeometricSquare P (1 - m⁻¹) := by
    rw [← mul_assoc, mul_inv_cancel₀ hm₀.ne', one_mul]
  have hL₁ := mul_le_mul_of_nonneg_left hL hm₀.le
  have hU₁ := mul_le_mul_of_nonneg_left hU hm₀.le
  rw [hCancel] at hL₁ hU₁
  exact ⟨hSum, by nlinarith only [hL₁], by nlinarith only [hU₁]⟩

end KacFiniteMomentLimitSet
