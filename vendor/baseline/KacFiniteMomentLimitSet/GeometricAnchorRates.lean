import Mathlib

set_option autoImplicit false

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1600000 in
theorem exists_geometric_anchor_tail_rates {a η D : ℝ}
    (ha : 0 < a) (hη : 0 < η) (hηOne : η < 1) (hD : 0 < D) :
    ∃ q C K : ℝ, 0 < q ∧ q < 1 ∧ 0 < C ∧ 0 < K ∧ ∀ T ≥ 0,
      q ^ ⌊a * T⌋₊ + (1 - η) ^ ⌈C * T⌉₊ ≤ K * Real.exp (-(D * T)) := by
  let q := Real.exp (-(2 * D / a))
  let s := 1 - η
  let C := 2 * D / (-Real.log s)
  let K := Real.exp (2 * D / a) + 1
  have hs : 0 < s := sub_pos.mpr hηOne
  have hsOne : s < 1 := by dsimp only [s]; linarith only [hη]
  have hLog : 0 < -Real.log s := neg_pos.mpr (Real.log_neg hs hsOne)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨q, C, K, Real.exp_pos _, Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (div_pos (by positivity) ha)), hC,
    by dsimp only [K]; positivity, ?_⟩
  intro T hT
  have hSmall : q ^ ⌊a * T⌋₊ ≤ Real.exp (2 * D / a) * Real.exp (-(2 * D * T)) := by
    have hFloor := Nat.lt_floor_add_one (a * T)
    have hMul := mul_le_mul_of_nonneg_left hFloor.le (show 0 ≤ 2 * D / a by positivity)
    have hRel : (2 * D / a) * (a * T) = 2 * D * T := by field_simp
    rw [hRel] at hMul
    dsimp only [q]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [hMul]
  have hAnchor : s ^ ⌈C * T⌉₊ ≤ Real.exp (-(2 * D * T)) := by
    have hCeil := Nat.le_ceil (C * T)
    have hMul := mul_le_mul_of_nonpos_right hCeil (Real.log_neg hs hsOne).le
    have hRel : C * Real.log s = -(2 * D) := by
      dsimp only [C]
      field_simp [(Real.log_neg hs hsOne).ne]
    have hPow : s ^ ⌈C * T⌉₊ = Real.exp ((⌈C * T⌉₊ : ℝ) * Real.log s) := by
      rw [Real.exp_nat_mul, Real.exp_log hs]
    rw [hPow]
    apply Real.exp_le_exp.mpr
    have hEq : (C * T) * Real.log s = -(2 * D * T) := by rw [mul_right_comm, hRel]; ring
    exact hMul.trans_eq hEq
  have hDecay : Real.exp (-(2 * D * T)) ≤ Real.exp (-(D * T)) :=
    Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hD.le hT])
  calc
    _ ≤ Real.exp (2 * D / a) * Real.exp (-(2 * D * T)) + Real.exp (-(2 * D * T)) := add_le_add hSmall hAnchor
    _ = K * Real.exp (-(2 * D * T)) := by dsimp only [K]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hDecay (by dsimp only [K]; positivity)

end KacFiniteMomentLimitSet
