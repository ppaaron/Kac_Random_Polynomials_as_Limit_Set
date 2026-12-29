import KacSecondMomentLimitSet.ProfileFreshProduct

set_option autoImplicit false

namespace KacSecondMomentLimitSet

theorem profile_omitted_power_bound {pmin K h w : ℝ} (hp : 0 < pmin) (hpOne : pmin ≤ 1)
    (hK : 0 < K) (hh : 0 < h) (hw : 0 < w) (m C : ℕ)
    (hOmitted : (m : ℝ) ≤ (C : ℝ) + Real.log (K / h) / w) :
    1 / pmin ^ m ≤ (1 / pmin ^ C) * (K / h) ^ ((-Real.log pmin) / w) := by
  have hLog : 0 ≤ -Real.log pmin := neg_nonneg.mpr (Real.log_nonpos hp.le hpOne)
  have hPow (k : ℕ) : pmin ^ k = Real.exp ((k : ℝ) * Real.log pmin) := by
    rw [Real.exp_nat_mul, Real.exp_log hp]
  have hInverse (k : ℕ) : 1 / pmin ^ k = Real.exp ((k : ℝ) * (-Real.log pmin)) := by
    rw [hPow, one_div, ← Real.exp_neg]
    congr 1
    ring
  calc
    _ = Real.exp ((m : ℝ) * (-Real.log pmin)) := hInverse m
    _ ≤ Real.exp (((C : ℝ) + Real.log (K / h) / w) * (-Real.log pmin)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hOmitted hLog)
    _ = (1 / pmin ^ C) * (K / h) ^ ((-Real.log pmin) / w) := by
      rw [hInverse, Real.rpow_def_of_pos (div_pos hK hh), ← Real.exp_add]
      congr 1
      ring

theorem profile_scan_exponent_lt_one {pmin w : ℝ} (hw : 0 < w) (hSlack : -Real.log pmin < w) :
    (-Real.log pmin) / w < 1 := (div_lt_one hw).mpr hSlack

end KacSecondMomentLimitSet
