import KacFiniteMomentLimitSet.FilteredDimensionParameters
import KacLimitSet2611.KacOriginJetGeometry

set_option autoImplicit false

open KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem filtered_selected_order_geometry
    {a₁ b η ε : ℝ} (ha₁ : 0 < a₁) (hη : 0 < η)
    (hε : ε ≤ η / 16) (hGap : 8 * η ≤ b - a₁) (hSmall : a₁ + η ≤ 1 / 4)
    {h : ℕ} (hh : 8 ≤ h) (hDim : 8 ≤ η * (h : ℝ))
    (E : Finset ℕ) (hLoss : (E.card : ℝ) * Real.log (Real.exp 1 + (h : ℝ)) ≤ ε * (h : ℝ))
    (j : Fin ⌊η * (h : ℝ)⌋₊) :
    let q := ⌈a₁ * (h : ℝ)⌉₊ + j.val
    0 < q ∧ a₁ * (h : ℝ) ≤ (q : ℝ) ∧ 2 * q ≤ h ∧
      (q : ℝ) + 4 * (E.card : ℝ) + 3 < b * (h : ℝ) := by
  dsimp only
  let q₀ := ⌈a₁ * (h : ℝ)⌉₊
  let d := ⌊η * (h : ℝ)⌋₊
  have hhReal : 8 ≤ (h : ℝ) := by exact_mod_cast hh
  have hhPos : 0 < (h : ℝ) := by linarith only [hhReal]
  have hq₀ : 0 < q₀ := Nat.ceil_pos.mpr (mul_pos ha₁ hhPos)
  have hLo : a₁ * (h : ℝ) ≤ ((q₀ + j.val : ℕ) : ℝ) := by
    have h := Nat.le_ceil (a₁ * (h : ℝ))
    push_cast
    nlinarith only [h, Nat.cast_nonneg (α := ℝ) j.val]
  have hDimUpper : (d : ℝ) ≤ η * (h : ℝ) := Nat.floor_le (mul_nonneg hη.le hhPos.le)
  have hj : (j.val : ℝ) < (d : ℝ) := Nat.cast_lt.mpr j.isLt
  have hqCeil : (q₀ : ℝ) < a₁ * (h : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hqHi : ((q₀ + j.val : ℕ) : ℝ) < (a₁ + η) * (h : ℝ) + 1 := by
    push_cast
    nlinarith only [hqCeil, hj, hDimUpper]
  have hOrder : 2 * (q₀ + j.val) ≤ h := by
    have hSmallH := mul_le_mul_of_nonneg_right hSmall hhPos.le
    have hReal : 2 * (((q₀ + j.val : ℕ) : ℝ)) ≤ (h : ℝ) := by nlinarith only [hqHi, hSmallH, hhReal]
    exact_mod_cast hReal
  have hGapH := mul_le_mul_of_nonneg_right hGap hhPos.le
  have hLog : 1 ≤ Real.log (Real.exp 1 + (h : ℝ)) := by
    calc
      _ = Real.log (Real.exp 1) := (Real.log_exp (1 : ℝ)).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) (by linarith only [hhPos])
  have hKLog : (E.card : ℝ) ≤ (E.card : ℝ) * Real.log (Real.exp 1 + (h : ℝ)) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg E.card)
  have hK := (hKLog.trans hLoss).trans (mul_le_mul_of_nonneg_right hε hhPos.le)
  refine ⟨by omega, hLo, hOrder, ?_⟩
  nlinarith only [hqHi, hK, hGapH, hDim]

end KacFiniteMomentLimitSet
