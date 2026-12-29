import KacFiniteMomentLimitSet.FilteredDimensionParameters

set_option autoImplicit false

namespace KacFiniteMomentLimitSet

theorem exists_filtered_common_parameters {a₁ b ηmax γ : ℝ}
    (ha₁ : 0 < a₁) (ha₁Small : a₁ < 1 / 4) (hab : a₁ < b)
    (hηmax : 0 < ηmax) (hγ : 0 < γ) :
    ∃ η ε : ℝ, 0 < η ∧ η ≤ ηmax ∧ a₁ + η ≤ 1 / 4 ∧ 0 < ε ∧ ε ≤ η / 16 ∧
      8 * η ≤ b - a₁ ∧ 1 ≤ 16 * Real.exp 1 * b / η ∧
      η * Real.log (16 * Real.exp 1 * b / η) + 9 * η ^ 2 / a₁ +
        (Real.log (1 + 4 * b) + 1) * ε ≤ γ ∧
      (Real.log (1 + 4 * b) + 1) * ε + 25 * ε ^ 2 / a₁ ≤ 1 / 8 := by
  let M := min ηmax ((1 / 4 - a₁) / 2)
  have hM : 0 < M := lt_min hηmax (div_pos (sub_pos.mpr ha₁Small) (by norm_num))
  obtain ⟨η, ε₀, hη, hηM, hε₀, hε₀η, hGap, hBase, hExponent⟩ :=
    exists_filtered_dimension_parameters ha₁ hab hM hγ
  let D := Real.log (1 + 4 * b) + 1
  have hb : 0 < b := ha₁.trans hab
  have hD : 0 < D := by
    have hLog : 0 ≤ Real.log (1 + 4 * b) := Real.log_nonneg (by linarith only [hb])
    dsimp only [D]
    linarith only [hLog]
  let ε := min ε₀ (min (a₁ / 200) (1 / (16 * (D + 1))))
  have hε : 0 < ε := lt_min hε₀ (lt_min (by positivity) (by positivity))
  have hεOld : ε ≤ ε₀ := min_le_left _ _
  have hεA : ε ≤ a₁ / 200 := (min_le_right _ _).trans (min_le_left _ _)
  have hεD : ε ≤ 1 / (16 * (D + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hηSmall : η ≤ (1 / 4 - a₁) / 2 := hηM.trans (min_le_right _ _)
  have hQuad : 25 * ε ^ 2 / a₁ ≤ ε / 8 := by
    apply (div_le_iff₀ ha₁).mpr
    have hSq := mul_le_mul_of_nonneg_left hεA hε.le
    nlinarith only [hSq]
  have hDE : (D + 1) * ε ≤ 1 / 16 := by
    have h := (le_div_iff₀ (show 0 < 16 * (D + 1) by positivity)).mp hεD
    nlinarith only [h]
  refine ⟨η, ε, hη, hηM.trans (min_le_left _ _), by linarith only [hηSmall, ha₁Small],
    hε, hεOld.trans hε₀η, hGap, hBase, ?_, ?_⟩
  · apply le_trans _ hExponent
    have h := mul_le_mul_of_nonneg_left hεOld hD.le
    dsimp only [D] at h
    linarith only [h]
  · change D * ε + 25 * ε ^ 2 / a₁ ≤ 1 / 8
    nlinarith only [hQuad, hDE, hε.le]

end KacFiniteMomentLimitSet
