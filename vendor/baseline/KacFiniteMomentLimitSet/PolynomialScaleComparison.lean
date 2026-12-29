import KacFiniteMomentLimitSet.PolynomialScaleNorm

set_option autoImplicit false

open Polynomial

namespace KacFiniteMomentLimitSet

theorem polynomial_geometric_scale_ratio_dilation (k : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ m M : ℝ, 2 ≤ m → 2 ≤ M → m ≤ A * M →
      ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k →
        polynomialGeometricSquare P (1 - m⁻¹) / polynomialGeometricSquare P (1 - M⁻¹) ≤ B * m / M := by
  obtain ⟨c, C, hc, hC, hBounds⟩ := polynomial_geometric_scale_norm k
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  let B : ℝ := C * A ^ (2 * k) / c
  have hB : 0 < B := div_pos (mul_pos hC (pow_pos hA₀ _)) hc
  refine ⟨B, hB, ?_⟩
  intro m M hm hM hScale P hP hDegree
  have hm₀ : 0 < m := by linarith only [hm]
  have hM₀ : 0 < M := by linarith only [hM]
  have hS : 0 < polynomialScaleSquare k P M := polynomialScaleSquare_positive k hP hDegree hM₀
  have hNative := (hBounds M hM P hDegree).2.1
  have hDen : 0 < polynomialGeometricSquare P (1 - M⁻¹) :=
    (mul_pos (mul_pos hc hM₀) hS).trans_le hNative
  have hUpper := (hBounds m hm P hDegree).2.2
  have hDilation := polynomialScaleSquare_dilation k P hm₀.le hM₀.le hA hScale
  have hUpper₁ := hUpper.trans (mul_le_mul_of_nonneg_left hDilation (mul_pos hC hm₀).le)
  apply (div_le_iff₀ hDen).mpr
  have hMul := mul_le_mul_of_nonneg_left hNative (div_pos (mul_pos hB hm₀) hM₀).le
  have hCancel : (B * m / M) * (c * M * polynomialScaleSquare k P M) =
      C * m * (A ^ (2 * k) * polynomialScaleSquare k P M) := by
    dsimp only [B]
    field_simp
  rw [hCancel] at hMul
  exact hUpper₁.trans hMul

theorem polynomial_geometric_scale_ratio (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ m M : ℝ, 2 ≤ m → 2 ≤ M → m ≤ 2 * M →
      ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k →
        polynomialGeometricSquare P (1 - m⁻¹) / polynomialGeometricSquare P (1 - M⁻¹) ≤ B * m / M := by
  obtain ⟨c, C, hc, hC, hBounds⟩ := polynomial_geometric_scale_norm k
  let B : ℝ := C * (2 : ℝ) ^ (2 * k) / c
  have hB : 0 < B := div_pos (mul_pos hC (pow_pos (by norm_num) _)) hc
  refine ⟨B, hB, ?_⟩
  intro m M hm hM hScale P hP hDegree
  have hm₀ : 0 < m := by linarith only [hm]
  have hM₀ : 0 < M := by linarith only [hM]
  have hS : 0 < polynomialScaleSquare k P M := polynomialScaleSquare_positive k hP hDegree hM₀
  have hNative := (hBounds M hM P hDegree).2.1
  have hDen : 0 < polynomialGeometricSquare P (1 - M⁻¹) :=
    (mul_pos (mul_pos hc hM₀) hS).trans_le hNative
  have hUpper := (hBounds m hm P hDegree).2.2
  have hDilation := polynomialScaleSquare_dilation k P hm₀.le hM₀.le (by norm_num : (1 : ℝ) ≤ 2) hScale
  have hUpper₁ := hUpper.trans (mul_le_mul_of_nonneg_left hDilation (mul_pos hC hm₀).le)
  apply (div_le_iff₀ hDen).mpr
  have hMul := mul_le_mul_of_nonneg_left hNative (div_pos (mul_pos hB hm₀) hM₀).le
  have hCancel : (B * m / M) * (c * M * polynomialScaleSquare k P M) =
      C * m * ((2 : ℝ) ^ (2 * k) * polynomialScaleSquare k P M) := by
    dsimp only [B]
    field_simp
  rw [hCancel] at hMul
  exact hUpper₁.trans hMul

end KacFiniteMomentLimitSet
