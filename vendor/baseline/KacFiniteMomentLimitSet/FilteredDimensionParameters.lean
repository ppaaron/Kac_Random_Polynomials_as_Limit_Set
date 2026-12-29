import KacLimitSet2611.KacOriginDimensionExponent

set_option autoImplicit false

open KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem admissible_filter_dimension_geometry {η ε h a₁ b : ℝ} {k : ℕ}
    (hη : 0 < η) (hh : 1 ≤ h) (hLarge : 8 ≤ η * h)
    (hε : ε ≤ η / 16) (hGap : 8 * η ≤ b - a₁)
    (hLoss : (k : ℝ) * Real.log (Real.exp 1 + h) ≤ ε * h) :
    let d := ⌊η * h⌋₊
    2 ≤ d ∧ (d : ℝ) ≤ η * h ∧ η * h / 2 ≤ ((d - 1 : ℕ) : ℝ) ∧
      (d : ℝ) + 4 * (k : ℝ) + 2 ≤ 3 * η * h ∧
      a₁ * h + (d : ℝ) + 4 * (k : ℝ) + 3 < b * h := by
  dsimp only
  let d := ⌊η * h⌋₊
  have hhPos : 0 < h := zero_lt_one.trans_le hh
  have hFloorUpper : (d : ℝ) ≤ η * h := Nat.floor_le (mul_nonneg hη.le hhPos.le)
  have hFloorLower : η * h < (d : ℝ) + 1 := Nat.lt_floor_add_one _
  have hd : 2 ≤ d := by
    have hReal : (2 : ℝ) ≤ (d : ℝ) := by linarith only [hLarge, hFloorLower]
    exact_mod_cast hReal
  have hLog : 1 ≤ Real.log (Real.exp 1 + h) := by
    calc
      _ = Real.log (Real.exp 1) := (Real.log_exp (1 : ℝ)).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) (by linarith only [hhPos])
  have hKLog : (k : ℝ) ≤ (k : ℝ) * Real.log (Real.exp 1 + h) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg k)
  have hK : (k : ℝ) ≤ ε * h := hKLog.trans hLoss
  have hKη : (k : ℝ) ≤ (η / 16) * h := hK.trans (mul_le_mul_of_nonneg_right hε hhPos.le)
  have hGapH := mul_le_mul_of_nonneg_right hGap hhPos.le
  refine ⟨hd, hFloorUpper, ?_, ?_, ?_⟩
  · rw [Nat.cast_sub (by omega : (1 : ℕ) ≤ d), Nat.cast_one]
    linarith only [hFloorLower, hLarge]
  · nlinarith only [hFloorUpper, hKη, hLarge]
  · nlinarith only [hFloorUpper, hKη, hGapH, hLarge]

theorem exists_filtered_dimension_parameters {a₁ b ηmax γ : ℝ}
    (ha₁ : 0 < a₁) (hab : a₁ < b) (hηmax : 0 < ηmax) (hγ : 0 < γ) :
    ∃ η ε : ℝ, 0 < η ∧ η ≤ ηmax ∧ 0 < ε ∧ ε ≤ η / 16 ∧
      8 * η ≤ b - a₁ ∧ 1 ≤ 16 * Real.exp 1 * b / η ∧
      η * Real.log (16 * Real.exp 1 * b / η) + 9 * η ^ 2 / a₁ +
        (Real.log (1 + 4 * b) + 1) * ε ≤ γ := by
  have hb : 0 < b := ha₁.trans hab
  let C := 16 * Real.exp 1 * b
  let M := min ηmax (min ((b - a₁) / 8) C)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hM : 0 < M := lt_min hηmax (lt_min (div_pos (sub_pos.mpr hab) (by norm_num)) hC)
  obtain ⟨η, hη, hηM, hExp⟩ := exists_fraction_with_log_and_square_loss_le
    (C := C) (K := 9 / a₁) hC (half_pos hγ) hM
  let D := Real.log (1 + 4 * b) + 1
  have hD : 0 < D := by
    have hLog : 0 ≤ Real.log (1 + 4 * b) := Real.log_nonneg (by linarith only [hb])
    dsimp only [D]
    linarith only [hLog]
  let ε := min (η / 16) (γ / (2 * D))
  have hε : 0 < ε := lt_min (div_pos hη (by norm_num)) (div_pos hγ (by positivity))
  have hηBound : η ≤ (b - a₁) / 8 := hηM.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηC : η ≤ C := hηM.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεExp : D * ε ≤ γ / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * D by positivity)).mp (min_le_right (η / 16) (γ / (2 * D)))
    dsimp only [ε]
    nlinarith only [h]
  refine ⟨η, ε, hη, hηM.trans (min_le_left _ _), hε, min_le_left _ _,
    (by nlinarith only [(le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mp hηBound]), ?_, ?_⟩
  · exact (one_le_div hη).mpr hηC
  · dsimp only [C] at hExp
    dsimp only [D] at hεExp
    rw [show (9 / a₁) * η ^ 2 = 9 * η ^ 2 / a₁ by ring] at hExp
    linarith only [hExp, hεExp]

end KacFiniteMomentLimitSet
