import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

namespace KacSecondMomentLimitSet

theorem threshold_log_cost_monotone {H h c : ℝ} (hH : 0 < H) (hHh : H ≤ h) :
    H * (1 + |c - Real.log H|) ≤ h * (1 + |c - Real.log h|) := by
  have hh : 0 < h := hH.trans_le hHh
  have hLog : Real.log H ≤ Real.log h := Real.log_le_log hH hHh
  have hRatio := Real.log_le_sub_one_of_pos (div_pos hh hH)
  rw [Real.log_div hh.ne' hH.ne'] at hRatio
  have hBound := mul_le_mul_of_nonneg_left hRatio hH.le
  have hDiv : H * (h / H - 1) = h - H := by field_simp
  rw [hDiv] at hBound
  have hAbs : |c - Real.log H| ≤ |c - Real.log h| + (Real.log h - Real.log H) := by
    calc
      _ = |(c - Real.log h) + (Real.log h - Real.log H)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ = _ := by rw [abs_of_nonneg (sub_nonneg.mpr hLog)]
  have hSmall := mul_le_mul_of_nonneg_left hAbs hH.le
  have hExtra := mul_nonneg (sub_nonneg.mpr hHh) (abs_nonneg (c - Real.log h))
  nlinarith only [hSmall, hBound, hExtra]

theorem scaled_log_distance_identity {H h z : ℝ} (hH : 0 < H) (hh : 0 < h) (hz : 0 < z) :
    Real.log (z / h) = (Real.log z - Real.log H) - Real.log (h / H) := by
  rw [Real.log_div hz.ne' hh.ne', Real.log_div hh.ne' hH.ne']
  ring

end KacSecondMomentLimitSet
