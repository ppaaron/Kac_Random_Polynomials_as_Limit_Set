import KacSecondMomentLimitSet.GeometricDeletedCellApproximation

set_option autoImplicit false

namespace KacSecondMomentLimitSet

theorem exists_deleted_cell_parameters {ε δ ρ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 ≤ ρ) :
    ∃ cut w η₀ η₁ : ℝ, 0 < cut ∧ 0 ≤ w ∧ 0 < η₀ ∧ 0 < η₁ ∧
      (18 * Real.exp 2) * (cut * geometricLatticeConstant + Real.exp (-w) * geometricHalfLatticeConstant) ≤ ε ∧
      η₁ = δ / 8 ∧
      ∀ (T k W : ℝ), 0 ≤ T → k ≤ η₀ * T → W ≤ η₁ * T →
        (4 * w + 4 * ρ + 2) * k + 4 * W ≤ δ * T := by
  let C := 18 * Real.exp 2
  have hC : 0 < C := by dsimp only [C]; positivity
  let cut := ε / (2 * C * geometricLatticeConstant)
  have hCut : 0 < cut := by dsimp only [cut]; exact div_pos hε (by have hh := geometricLatticeConstant_positive; positivity)
  let H := max 1 (2 * C * geometricHalfLatticeConstant / ε)
  let w := Real.log H
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  have hw : 0 ≤ w := Real.log_nonneg (le_max_left _ _)
  have hGood : C * (cut * geometricLatticeConstant) = ε / 2 := by
    dsimp only [cut]
    field_simp [hC.ne', geometricLatticeConstant_positive.ne']
  have hBad : C * (Real.exp (-w) * geometricHalfLatticeConstant) ≤ ε / 2 := by
    rw [show w = Real.log H from rfl, Real.exp_neg, Real.exp_log hH]
    have hSize := (div_le_iff₀ hε).mp (show 2 * C * geometricHalfLatticeConstant / ε ≤ H from le_max_right _ _)
    have hIdentity : C * (H⁻¹ * geometricHalfLatticeConstant) = (C * geometricHalfLatticeConstant) / H := by ring
    rw [hIdentity]
    exact (div_le_iff₀ hH).mpr (by nlinarith only [hSize])
  let cost := 4 * w + 4 * ρ + 2
  have hCost : 0 ≤ cost := by dsimp only [cost]; linarith only [hw, hρ]
  let η₀ := δ / (2 * (cost + 1))
  let η₁ := δ / 8
  have hη₀ : 0 < η₀ := by dsimp only [η₀]; positivity
  have hη₁ : 0 < η₁ := by dsimp only [η₁]; positivity
  refine ⟨cut, w, η₀, η₁, hCut, hw, hη₀, hη₁, ?_, rfl, ?_⟩
  · change C * (cut * geometricLatticeConstant + Real.exp (-w) * geometricHalfLatticeConstant) ≤ ε
    rw [mul_add, hGood]
    linarith only [hBad]
  · intro T k W hT hk hW
    have hCount : cost * η₀ ≤ δ / 2 := by
      have hDen : 0 < 2 * (cost + 1) := by positivity
      have hIdentity : cost * η₀ = (cost * δ) / (2 * (cost + 1)) := by dsimp only [η₀]; ring
      rw [hIdentity]
      apply (div_le_iff₀ hDen).mpr
      nlinarith only [hδ]
    have hk' := mul_le_mul_of_nonneg_left hk hCost
    have hCountT := mul_le_mul_of_nonneg_right hCount hT
    have hW' := mul_le_mul_of_nonneg_left hW (by norm_num : (0 : ℝ) ≤ 4)
    dsimp only [η₁] at hW'
    change cost * k + 4 * W ≤ δ * T
    nlinarith only [hk', hCountT, hW']

end KacSecondMomentLimitSet
