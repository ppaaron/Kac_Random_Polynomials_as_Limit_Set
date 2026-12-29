import KacSecondMomentLimitSet.NormalizedBlockTaylor
import KacSecondMomentLimitSet.CompressionBandWidths

set_option autoImplicit false

namespace KacSecondMomentLimitSet

noncomputable def compressionCellCost (q : ℕ) (w ρ : ℝ) : ℝ :=
  37 + (1 / 2) * (Real.log (q : ℝ) + (1 + w) / q) +
    (w + Real.log (blockTaylorConstant q)) / (2 * (q : ℝ) + 2) + 4 * ρ

theorem compressionCellCost_nonnegative {q : ℕ} (hq : 1 ≤ q) {w ρ : ℝ}
    (hw : 0 ≤ w) (hρ : 0 ≤ ρ) : 0 ≤ compressionCellCost q w ρ := by
  have hqreal : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hLogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hqreal
  have hLogC : 0 ≤ Real.log (blockTaylorConstant q) := Real.log_nonneg (blockTaylorConstant_ge_one q)
  dsimp only [compressionCellCost]
  positivity

theorem exists_compression_degree_before_accuracy {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ w ≥ 0, ∀ ρ ≥ 0, ∀ η₁ > 0,
      ∃ η > 0, ∀ (T k V : ℝ), 0 ≤ T → k ≤ η * T → V ≤ B * T →
        compressionCellCost q w ρ * k + V / q ≤ δ * T ∧ k + 1 ≤ η₁ * T + 1 := by
  let q := max 1 ⌈2 * B / δ⌉₊
  have hq : 1 ≤ q := le_max_left _ _
  have hqreal : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hRatio : B / (q : ℝ) ≤ δ / 2 := by
    have hLow : 2 * B / δ ≤ (q : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    apply (div_le_iff₀ hqreal).mpr
    have hh := (div_le_iff₀ hδ).mp hLow
    nlinarith only [hh]
  refine ⟨q, hq, ?_⟩
  intro w hw ρ hρ η₁ hη₁
  let C := compressionCellCost q w ρ
  have hC : 0 ≤ C := compressionCellCost_nonnegative hq hw hρ
  let η := min η₁ (δ / (2 * (C + 1)))
  have hη : 0 < η := lt_min hη₁ (by positivity)
  refine ⟨η, hη, ?_⟩
  intro T k V hT hk hV
  have hη₁bound : k ≤ η₁ * T := hk.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hT)
  have hSmall : k ≤ (δ / (2 * (C + 1))) * T := hk.trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hT)
  have hCη : C * (δ / (2 * (C + 1))) ≤ δ / 2 := by
    have hId : (C + 1) * (δ / (2 * (C + 1))) = δ / 2 := by
      field_simp [ne_of_gt (show 0 < C + 1 by positivity)] <;> ring
    have hPos : 0 ≤ δ / (2 * (C + 1)) := by positivity
    nlinarith only [hId, hPos]
  have hCell₁ := mul_le_mul_of_nonneg_left hSmall hC
  have hCell₂ := mul_le_mul_of_nonneg_right hCη hT
  have hCell : C * k ≤ (δ / 2) * T := by nlinarith only [hCell₁, hCell₂]
  have hAmp : V / (q : ℝ) ≤ (δ / 2) * T := by
    have hh := div_le_div_of_nonneg_right hV hqreal.le
    have hRat := mul_le_mul_of_nonneg_right hRatio hT
    calc
      _ ≤ B * T / (q : ℝ) := hh
      _ = (B / (q : ℝ)) * T := by ring
      _ ≤ _ := hRat
  exact ⟨by linarith only [hCell, hAmp], by linarith only [hη₁bound]⟩

end KacSecondMomentLimitSet
