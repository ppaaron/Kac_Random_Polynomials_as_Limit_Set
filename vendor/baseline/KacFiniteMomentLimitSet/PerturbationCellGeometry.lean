import Mathlib

set_option autoImplicit false

namespace KacFiniteMomentLimitSet

theorem perturbation_cell_geometry {rG rA rH ε : ℝ}
    (hG : 0 < rG) (hA : 0 < rA) (hH : 0 < rH) (hε : 0 < ε) (D : ℝ) :
    ∃ R L : ℝ, 0 < R ∧ 0 < L ∧ L ≤ 1 ∧ 2 * L < R ∧
      R + L ≤ rG / 2 ∧ R + L ≤ rA ∧ R + L ≤ rH ∧
      8 * (D + 2) ≤ ε * Real.log (R / (2 * L)) := by
  let R : ℝ := min (rG / 4) (min (rA / 4) (min (rH / 4) (1 / 4)))
  have hR : 0 < R := lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  have hRG : R ≤ rG / 4 := min_le_left _ _
  have hRA : R ≤ rA / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hRH : R ≤ rH / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hR₁ : R ≤ 1 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let Q : ℝ := 8 * (|D| + 2) / ε
  have hQ : 0 < Q := div_pos (by positivity) hε
  let L : ℝ := R / 16 * Real.exp (-Q)
  have hL : 0 < L := mul_pos (div_pos hR (by norm_num)) (Real.exp_pos _)
  have hLBound : L ≤ R / 16 := by
    have hExp : Real.exp (-Q) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hQ.le)
    exact (mul_le_mul_of_nonneg_left hExp (by positivity : 0 ≤ R / 16)).trans_eq (mul_one _)
  have hRatio : R / (2 * L) = 8 * Real.exp Q := by
    dsimp only [L]
    rw [Real.exp_neg]
    field_simp
    <;> ring
  have hLog : Q ≤ Real.log (R / (2 * L)) := by
    have hCompare : Real.exp Q ≤ R / (2 * L) := by rw [hRatio]; nlinarith only [Real.exp_pos Q]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos Q) hCompare
  have hCost : 8 * (D + 2) ≤ ε * Q := by
    dsimp only [Q]
    have hMul : ε * (8 * (|D| + 2) / ε) = 8 * (|D| + 2) := by field_simp
    rw [hMul]
    linarith only [le_abs_self D]
  refine ⟨R, L, hR, hL, ?_, ?_, ?_, ?_, ?_, hCost.trans (mul_le_mul_of_nonneg_left hLog hε.le)⟩
  · linarith only [hLBound, hR₁]
  · linarith only [hLBound, hR]
  · linarith only [hLBound, hRG, hR]
  · linarith only [hLBound, hRA, hR]
  · linarith only [hLBound, hRH, hR]

end KacFiniteMomentLimitSet
