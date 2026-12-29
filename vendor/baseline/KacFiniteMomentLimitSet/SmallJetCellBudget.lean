import KacFiniteMomentLimitSet.ShortCellSamplingScales

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

noncomputable def smallJetCellThreshold (ε T : ℝ) : ℕ := ⌈ε * T ^ (1 / 4 : ℝ)⌉₊

theorem smallJetCellThreshold_bounds {ε T : ℝ} (hε : 0 < ε) (hT : 1 ≤ T) :
    ε * T ^ (1 / 4 : ℝ) ≤ (smallJetCellThreshold ε T : ℝ) ∧
      (smallJetCellThreshold ε T : ℝ) ≤ (ε + 1) * T ^ (1 / 4 : ℝ) := by
  have hPow : 1 ≤ T ^ (1 / 4 : ℝ) := Real.one_le_rpow hT (by norm_num)
  refine ⟨Nat.le_ceil _, ?_⟩
  have hCeil := Nat.ceil_lt_add_one (mul_nonneg hε.le (Real.rpow_nonneg (zero_le_one.trans hT) (1 / 4 : ℝ)))
  change (smallJetCellThreshold ε T : ℝ) < ε * T ^ (1 / 4 : ℝ) + 1 at hCeil
  nlinarith only [hCeil, hPow]

theorem eventually_small_jet_cell_exponential_budget {κ ε c₀ C Q : ℝ}
    (hκ : 3 / 4 < κ) (hε : 0 < ε) (hc₀ : 0 < c₀) (hC : 0 < C) (hQ : 1 ≤ Q) (D : ℝ) :
    ∀ᶠ T : ℝ in atTop,
      (C * T ^ 2 * Real.exp (-c₀ * T ^ κ)) ^ (smallJetCellThreshold ε T) *
        Q ^ ((smallJetCellThreshold ε T) ^ 2) ≤ Real.exp (-D * T) := by
  let K : ℝ := |Real.log C| + 8 + (ε + 1) * Real.log Q
  have hGrowth₁ := (tendsto_rpow_atTop (by linarith only [hκ] : 0 < κ - 1 / 4)).eventually
    (eventually_ge_atTop (2 * K / c₀))
  have hGrowth₂ := (tendsto_rpow_atTop (sub_pos.mpr hκ)).eventually
    (eventually_ge_atTop (2 * (|D| + 1) / (c₀ * ε)))
  filter_upwards [hGrowth₁, hGrowth₂, eventually_ge_atTop (1 : ℝ)] with T hGrowth₁ hGrowth₂ hT
  let m : ℕ := smallJetCellThreshold ε T
  let U : ℝ := T ^ (1 / 4 : ℝ)
  let V : ℝ := T ^ κ
  let b : ℝ := C * T ^ 2 * Real.exp (-c₀ * T ^ κ)
  have hTPos : 0 < T := zero_lt_one.trans_le hT
  have hU : 1 ≤ U := Real.one_le_rpow hT (by norm_num)
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  have hV₀ : 0 ≤ V := Real.rpow_nonneg hTPos.le _
  have hQPos : 0 < Q := zero_lt_one.trans_le hQ
  have hLogQ : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have hm := smallJetCellThreshold_bounds hε hT
  have hmLo : ε * U ≤ (m : ℝ) := hm.1
  have hmHi : (m : ℝ) ≤ (ε + 1) * U := hm.2
  have hLogT : Real.log T ≤ 4 * U := by
    have h := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hU)
    dsimp only [U] at h
    rw [Real.log_rpow hTPos] at h
    linarith only [h]
  have hK : K * U ≤ c₀ / 2 * V := by
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc₀).mp hGrowth₁) hU₀
    have hPower : T ^ (κ - 1 / 4) * U = V := by
      dsimp only [U, V]
      rw [← Real.rpow_add hTPos, sub_add_cancel]
    have hReorder : T ^ (κ - 1 / 4) * c₀ * U = c₀ * V := by rw [mul_assoc, mul_comm c₀ U, ← mul_assoc, hPower, mul_comm]
    rw [hReorder] at h
    nlinarith only [h]
  have hb : 0 < b := by dsimp only [b]; positivity
  have hLogC : Real.log C ≤ |Real.log C| * U :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hU)
  have hBaseLog : Real.log b = Real.log C + 2 * Real.log T - c₀ * V := by
    dsimp only [b, V]
    rw [Real.log_mul (mul_ne_zero hC.ne' (pow_ne_zero _ hTPos.ne')) (Real.exp_ne_zero _),
      Real.log_mul hC.ne' (pow_ne_zero _ hTPos.ne'), Real.log_pow, Real.log_exp]
    ring
  have hLog : Real.log (b * Q ^ m) ≤ -(c₀ / 2) * V := by
    rw [Real.log_mul hb.ne' (pow_ne_zero _ hQPos.ne'), Real.log_pow, hBaseLog]
    have hMLog := mul_le_mul_of_nonneg_right hmHi hLogQ
    dsimp only [K] at hK
    nlinarith only [hLogC, hLogT, hMLog, hK]
  have hProduct : U * V = T * T ^ (κ - 3 / 4) := by
    dsimp only [U, V]
    conv_rhs => lhs; rw [← Real.rpow_one T]
    rw [← Real.rpow_add hTPos, ← Real.rpow_add hTPos]
    congr 1
    ring
  have hMain : D * T ≤ (c₀ / 2) * (m : ℝ) * V := by
    have hFirst := mul_le_mul_of_nonneg_right hmLo hV₀
    have hSecond := mul_le_mul_of_nonneg_right ((div_le_iff₀ (mul_pos hc₀ hε)).mp hGrowth₂) hTPos.le
    have hFirst' := mul_le_mul_of_nonneg_left hFirst (half_pos hc₀).le
    have hReorder : (ε * U) * V = ε * (T * T ^ (κ - 3 / 4)) := by rw [mul_assoc, hProduct]
    rw [hReorder] at hFirst'
    nlinarith only [hFirst', hSecond, hTPos, mul_le_mul_of_nonneg_right (le_abs_self D) hTPos.le]
  have hBase : b * Q ^ m ≤ Real.exp (-(c₀ / 2) * V) :=
    (Real.log_le_iff_le_exp (mul_pos hb (pow_pos hQPos m))).mp hLog
  change b ^ m * Q ^ (m ^ 2) ≤ _
  calc
    _ = (b * Q ^ m) ^ m := by rw [mul_pow b (Q ^ m), ← pow_mul, pow_two]
    _ ≤ Real.exp (-(c₀ / 2) * V) ^ m := pow_le_pow_left₀ (mul_pos hb (pow_pos hQPos m)).le hBase m
    _ = Real.exp ((m : ℝ) * (-(c₀ / 2) * V)) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hMain])

end KacFiniteMomentLimitSet
