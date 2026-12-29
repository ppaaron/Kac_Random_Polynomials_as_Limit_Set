import KacFiniteMomentLimitSet.RoundedDyadicBaseline

set_option autoImplicit false

namespace KacFiniteMomentLimitSet

theorem dyadic_log_height_denominator_lower {t h : ℝ} (ht : 0 < t) (hh : 1 ≤ h)
    {u : ℕ} (hu : 1 ≤ u) (hScale : t * (2 : ℝ) ^ u ≤ 2) :
    (1 + Real.log 2 * (u : ℝ)) / 2 ≤ 1 + Real.log (h / t) := by
  have hPow : 0 < (2 : ℝ) ^ u := by positivity
  have hRatio : (2 : ℝ) ^ u / 2 ≤ h / t := by
    apply (le_div_iff₀ ht).mpr
    nlinarith only [hScale, hh]
  have hLog := Real.log_le_log (div_pos hPow (by norm_num)) hRatio
  rw [Real.log_div hPow.ne' (by norm_num : (2 : ℝ) ≠ 0), Real.log_pow] at hLog
  have hLogPos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hLogOne : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have huReal : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hMul := mul_le_mul_of_nonneg_left huReal hLogPos
  nlinarith only [hLog, hLogOne, hMul]

theorem dyadic_baseline_dominates_height_scale {H A T t h : ℝ}
    (hH : 0 ≤ H) (hA : 0 ≤ A) (hT : 0 ≤ T) (ht : 0 < t) (hh : 1 ≤ h)
    {u : ℕ} (hu : 1 ≤ u) (hScale : t * (2 : ℝ) ^ u ≤ 2)
    (hLarge : (dyadicShallowBaseline (H + A * Real.log 2) A T u : ℝ) ≤ h) :
    A * Real.log (Real.exp 1 + T / (1 + Real.log (h / t))) ≤ h := by
  have hLogTwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hDen : 0 < 1 + Real.log 2 * (u : ℝ) := by positivity
  have hCompare := dyadic_log_height_denominator_lower ht hh hu hScale
  have hOther : 0 < 1 + Real.log (h / t) := (div_pos hDen (by norm_num)).trans_le hCompare
  have hRatio : T / (1 + Real.log (h / t)) ≤ 2 * (T / (1 + Real.log 2 * (u : ℝ))) := by
    have h := div_le_div_of_nonneg_left hT (div_pos hDen (by norm_num)) hCompare
    exact h.trans_eq (by field_simp <;> ring)
  have hArg : Real.exp 1 + T / (1 + Real.log (h / t)) ≤
      2 * (Real.exp 1 + T / (1 + Real.log 2 * (u : ℝ))) := by
    have hExp := Real.exp_pos (1 : ℝ)
    linarith only [hRatio, hExp]
  have hLog := Real.log_le_log (by positivity : (0 : ℝ) < Real.exp 1 + T / (1 + Real.log (h / t))) hArg
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity)] at hLog
  have hCost := mul_le_mul_of_nonneg_left hLog hA
  have hBase := Nat.le_ceil (H + A * Real.log 2 +
    A * Real.log (Real.exp 1 + T / (1 + Real.log 2 * (u : ℝ))))
  change H + A * Real.log 2 + A * Real.log (Real.exp 1 + T / (1 + Real.log 2 * (u : ℝ))) ≤
    (dyadicShallowBaseline (H + A * Real.log 2) A T u : ℝ) at hBase
  linarith only [hCost, hBase, hLarge, hH]

end KacFiniteMomentLimitSet
