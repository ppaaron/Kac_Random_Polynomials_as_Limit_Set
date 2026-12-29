import KacFiniteMomentLimitSet.SparseBlockParameters

set_option autoImplicit false

namespace KacFiniteMomentLimitSet

noncomputable def analyticBlockSize (T : ℝ) : ℕ := ⌈2 * Real.exp T⌉₊

theorem analyticBlockSize_lower (T : ℝ) : 2 * Real.exp T ≤ (analyticBlockSize T : ℝ) := Nat.le_ceil _

theorem analyticBlockSize_upper {T : ℝ} (hT : 0 ≤ T) : (analyticBlockSize T : ℝ) + 1 ≤ 4 * Real.exp T := by
  have h := Nat.ceil_lt_add_one (show 0 ≤ 2 * Real.exp T by positivity)
  have hExp := Real.one_le_exp hT
  change (analyticBlockSize T : ℝ) < 2 * Real.exp T + 1 at h
  linarith only [h, hExp]

theorem sparseBlockScale_upper_exponential {T q : ℝ} (hT : 0 ≤ T) (hq : 1 ≤ q) :
    (sparseBlockScale T q : ℝ) ≤ 2 * Real.exp T := by
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hQuot : T / q ≤ T := (div_le_self hT hq)
  have h := Nat.ceil_lt_add_one (Real.exp_pos (T / q)).le
  have hExp : Real.exp (T / q) ≤ Real.exp T := Real.exp_le_exp.mpr hQuot
  have hOne := Real.one_le_exp hT
  change (sparseBlockScale T q : ℝ) < Real.exp (T / q) + 1 at h
  linarith only [h, hExp, hOne]

end KacFiniteMomentLimitSet
