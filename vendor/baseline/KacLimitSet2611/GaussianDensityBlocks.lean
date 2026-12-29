import KacLimitSet2611.CenteredGaussianDensity

/-! Gaussian density on a block diagonal covariance and on its regression
shear at value zero. -/

open Matrix

namespace KacLimitSet2611

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem centeredGaussianPDF_nonneg (C : Matrix ι ι ℝ) (x : ι → ℝ) :
    0 ≤ centeredGaussianPDF C x := by
  unfold centeredGaussianPDF
  positivity

theorem centeredGaussianPDF_at_zero (C : Matrix ι ι ℝ) :
    centeredGaussianPDF C 0 =
      (Real.sqrt C.det)⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹)^Fintype.card ι := by
  simp [centeredGaussianPDF]

theorem centeredGaussianPDF_mul_mul_transpose_of_det_one
    (M C : Matrix ι ι ℝ) (hM : M.det = 1) (x : ι → ℝ) :
    centeredGaussianPDF (M * C * Mᵀ) (M *ᵥ x) = centeredGaussianPDF C x := by
  have hu : IsUnit M.det := hM ▸ isUnit_one
  have hquad : (M *ᵥ x) ⬝ᵥ ((M * C * Mᵀ)⁻¹ *ᵥ (M *ᵥ x)) =
      x ⬝ᵥ (C⁻¹ *ᵥ x) := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← mulVec_mulVec, ← mulVec_mulVec,
      mulVec_mulVec x M⁻¹ M, nonsing_inv_mul _ hu, one_mulVec,
      dotProduct_mulVec, ← mulVec_transpose, transpose_nonsing_inv, transpose_transpose,
      mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  simp only [centeredGaussianPDF, hquad, det_mul, det_transpose, hM, one_mul, mul_one]

theorem centeredGaussianPDF_blockDiagonal_at_value_zero
    (A D : Matrix ι ι ℝ) (hA : 0 < A.det) (hD : 0 < D.det) (y : ι → ℝ) :
    centeredGaussianPDF (fromBlocks A 0 0 D) (Sum.elim (0 : ι → ℝ) y) =
      centeredGaussianPDF A 0 * centeredGaussianPDF D y := by
  let x := Sum.elim (0 : ι → ℝ) y
  have huA : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hA.ne')
  have huD : IsUnit D := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hD.ne')
  have hmul : (fromBlocks A 0 0 D)⁻¹ *ᵥ x = Sum.elim (0 : ι → ℝ) (D⁻¹ *ᵥ y) := by
    rw [inv_fromBlocks_zero₁₂_of_isUnit_iff _ _ _ (iff_of_true huA huD), fromBlocks_mulVec]
    simp only [show x ∘ Sum.inl = (0 : ι → ℝ) from rfl, show x ∘ Sum.inr = y from rfl,
      Matrix.mul_zero, Matrix.zero_mul, neg_zero, mulVec_zero, zero_mulVec, add_zero, zero_add]
  have hquad : x ⬝ᵥ ((fromBlocks A 0 0 D)⁻¹ *ᵥ x) = y ⬝ᵥ (D⁻¹ *ᵥ y) := by
    rw [hmul]
    simp [x, dotProduct, Fintype.sum_sum_type]
  change centeredGaussianPDF (fromBlocks A 0 0 D) x = _
  rw [centeredGaussianPDF_at_zero, centeredGaussianPDF, centeredGaussianPDF, hquad,
    det_fromBlocks_zero₁₂, Real.sqrt_mul hA.le, _root_.mul_inv, Fintype.card_sum, pow_add]
  ring

theorem centeredGaussianPDF_blockShear_at_value_zero
    (A D B : Matrix ι ι ℝ) (hA : 0 < A.det) (hD : 0 < D.det) (y : ι → ℝ) :
    centeredGaussianPDF (fromBlocks 1 0 B 1 * fromBlocks A 0 0 D * (fromBlocks 1 0 B 1)ᵀ)
      (Sum.elim (0 : ι → ℝ) y) = centeredGaussianPDF A 0 * centeredGaussianPDF D y := by
  let M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks 1 0 B 1
  let x := Sum.elim (0 : ι → ℝ) y
  have hM : M.det = 1 := by simp [M]
  have hx : M *ᵥ x = x := by
    simp only [M, fromBlocks_mulVec, show x ∘ Sum.inl = (0 : ι → ℝ) from rfl,
      show x ∘ Sum.inr = y from rfl, one_mulVec, mulVec_zero, zero_mulVec, add_zero, zero_add]
    rfl
  change centeredGaussianPDF (M * fromBlocks A 0 0 D * Mᵀ) x = _
  calc
    _ = centeredGaussianPDF (M * fromBlocks A 0 0 D * Mᵀ) (M *ᵥ x) := by rw [hx]
    _ = centeredGaussianPDF (fromBlocks A 0 0 D) x :=
      centeredGaussianPDF_mul_mul_transpose_of_det_one M _ hM x
    _ = _ := centeredGaussianPDF_blockDiagonal_at_value_zero A D hA hD y

end KacLimitSet2611
