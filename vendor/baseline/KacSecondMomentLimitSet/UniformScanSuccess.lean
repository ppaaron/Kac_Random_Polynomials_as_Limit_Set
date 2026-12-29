import KacLimitSet2611.BlockSuccessPowerBound

set_option autoImplicit false

open MeasureTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 4000000 in
theorem uniform_scan_success_lower {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {K : ℕ} (hK : 1 ≤ K) (E : Fin K → Set Ω)
    (hMeas : ∀ i, MeasurableSet (E i)) {r p C : ℝ} (hr : 0 ≤ r) (hrOne : r < 1)
    (hp : 0 < p) (hC : 0 ≤ C) (hProduct : (K : ℝ) ^ (-r) ≤ p)
    (hLower : ∀ i, p / 2 ≤ P.real (E i)) (hUpper : ∀ i, P.real (E i) ≤ p)
    (hJoint : ∀ i j, i < j → P.real (E i ∩ E j) ≤
      C * p ^ 2 * (K : ℝ) ^ r * (((j.val - i.val : ℕ) : ℝ) ^ (-r))) :
    1 / (4 * (1 + 2 * C * (1 + (1 - r)⁻¹))) ≤ P.real (⋃ i, E i) := by
  let B := 1 + (1 - r)⁻¹
  have hGap : 0 < 1 - r := sub_pos.mpr hrOne
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hKReal : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  have hKPos : 0 < (K : ℝ) := zero_lt_one.trans_le hKReal
  have hLag := sum_power_lags_le hK hr hrOne
  have hPower : (K : ℝ) ^ r * (K : ℝ) ^ (1 - r) = (K : ℝ) := by
    rw [← Real.rpow_add hKPos, add_sub_cancel, Real.rpow_one]
  have hKernel : (K : ℝ) ^ r * (∑ n ∈ Finset.Icc 1 K, (n : ℝ) ^ (-r)) ≤ B * (K : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hLag (Real.rpow_nonneg hKPos.le r)
    change (K : ℝ) ^ r * _ ≤ (K : ℝ) ^ r * (B * (K : ℝ) ^ (1 - r)) at hh
    rw [show (K : ℝ) ^ r * (B * (K : ℝ) ^ (1 - r)) = B * ((K : ℝ) ^ r * (K : ℝ) ^ (1 - r)) by ring, hPower] at hh
    exact hh
  have hKP : 1 ≤ (K : ℝ) * p := by
    calc
      _ ≤ (K : ℝ) ^ (1 - r) := Real.one_le_rpow hKReal (sub_nonneg.mpr hrOne.le)
      _ = (K : ℝ) * (K : ℝ) ^ (-r) := by
        rw [show 1 - r = 1 + (-r) by ring, Real.rpow_add hKPos, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hProduct hKPos.le
  have hInput := finite_block_lag_union_lower E hMeas (C * p ^ 2 * (K : ℝ) ^ r) p (p / 2)
    (by positivity) (by positivity) (fun n => (n : ℝ) ^ (-r)) (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
    hLower hUpper hJoint
  let A := (K : ℝ) * p
  have hAPos : 0 < A := mul_pos hKPos hp
  have hASquare : A ≤ A ^ 2 := by dsimp only [A]; nlinarith only [hKP]
  have hDen : (K : ℝ) * (p + 2 * (C * p ^ 2 * (K : ℝ) ^ r) *
      ∑ n ∈ Finset.Icc 1 K, (n : ℝ) ^ (-r)) ≤ (1 + 2 * C * B) * A ^ 2 := by
    have hScaled := mul_le_mul_of_nonneg_left hKernel (show 0 ≤ 2 * (K : ℝ) * C * p ^ 2 by positivity)
    change (K : ℝ) * (p + 2 * (C * p ^ 2 * (K : ℝ) ^ r) * _) ≤ _
    have hIdentity : 2 * (K : ℝ) * C * p ^ 2 * (B * (K : ℝ)) = 2 * C * B * A ^ 2 := by dsimp only [A]; ring
    rw [hIdentity] at hScaled
    nlinarith only [hScaled, hASquare]
  have hBound : A ^ 2 / 4 ≤ P.real (⋃ i, E i) * ((1 + 2 * C * B) * A ^ 2) := by
    have hh := hInput.trans (mul_le_mul_of_nonneg_left hDen measureReal_nonneg)
    convert hh using 1 <;> dsimp only [A] <;> ring
  have hConstant : 0 < 4 * (1 + 2 * C * B) := by positivity
  apply (div_le_iff₀ hConstant).mpr
  have hReduced : (1 : ℝ) / 4 ≤ P.real (⋃ i, E i) * (1 + 2 * C * B) := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hAPos)
    convert hBound using 1 <;> ring
  change 1 ≤ P.real (⋃ i, E i) * (4 * (1 + 2 * C * B))
  linarith only [hReduced]

end KacSecondMomentLimitSet
