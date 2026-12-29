import KacSecondMomentLimitSet.CompressionParameterOrder

set_option autoImplicit false

namespace KacSecondMomentLimitSet

noncomputable def geometricLogSpacing : ℝ := (1 / 2) * Real.log 2

theorem geometricLogSpacing_positive : 0 < geometricLogSpacing := by
  dsimp only [geometricLogSpacing]
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

noncomputable def geometricLatticeConstant : ℝ :=
  2 * Real.exp geometricLogSpacing * (1 + 2 / geometricLogSpacing)

theorem geometricLatticeConstant_positive : 0 < geometricLatticeConstant := by
  have hh := geometricLogSpacing_positive
  dsimp only [geometricLatticeConstant]
  positivity

theorem exists_geometric_compression_parameters {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ ε > 0, ∀ ρ ≥ 0, ∀ η₁ > 0,
      ∃ u w η : ℝ, 0 < u ∧ 0 ≤ w ∧ 0 < η ∧
        geometricLatticeConstant * (Real.exp (-w) + (18 * Real.exp 2) * u) ≤ ε ∧
        ∀ (T k V : ℝ), 0 ≤ T → k ≤ η * T → V ≤ B * T →
          compressionCellCost q w ρ * k + V / q ≤ δ * T ∧ k + 1 ≤ η₁ * T + 1 := by
  obtain ⟨q, hq, hChoose⟩ := exists_compression_degree_before_accuracy hB hδ
  refine ⟨q, hq, ?_⟩
  intro ε hε ρ hρ η₁ hη₁
  let Λ := geometricLatticeConstant
  have hΛ : 0 < Λ := geometricLatticeConstant_positive
  let C := max 1 (2 * Λ / ε)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  let w := Real.log C
  have hw : 0 ≤ w := Real.log_nonneg (le_max_left _ _)
  let u := ε / (36 * Real.exp 2 * Λ)
  have hu : 0 < u := by dsimp only [u]; positivity
  have hBad : Λ * Real.exp (-w) ≤ ε / 2 := by
    rw [show w = Real.log C from rfl, Real.exp_neg, Real.exp_log hC, ← div_eq_mul_inv]
    apply (div_le_iff₀ hC).mpr
    have hLarge : 2 * Λ / ε ≤ C := le_max_right _ _
    have hh := (div_le_iff₀ hε).mp hLarge
    nlinarith only [hh]
  have hGood : Λ * ((18 * Real.exp 2) * u) = ε / 2 := by
    dsimp only [u]
    field_simp [hΛ.ne', (Real.exp_pos (2 : ℝ)).ne'] <;> ring
  obtain ⟨η, hη, hBudget⟩ := hChoose w hw ρ hρ η₁ hη₁
  refine ⟨u, w, η, hu, hw, hη, ?_, hBudget⟩
  change Λ * (Real.exp (-w) + (18 * Real.exp 2) * u) ≤ ε
  rw [mul_add, hGood]
  linarith only [hBad]

end KacSecondMomentLimitSet
