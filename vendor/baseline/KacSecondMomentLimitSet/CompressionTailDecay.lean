import KacSecondMomentLimitSet.CompressionBandWidths

set_option autoImplicit false

namespace KacSecondMomentLimitSet

theorem exponential_block_kernel_bound (s : ℝ) :
    Real.exp (s - Real.exp (2 * s) / 4) ≤ Real.exp 2 * Real.exp (-|s|) := by
  have hExp2 : Real.exp (2 * s) = (Real.exp s) ^ 2 := by
    rw [show 2 * s = s + s by ring, Real.exp_add, pow_two]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  by_cases hs : 0 ≤ s
  · rw [abs_of_nonneg hs]
    have he := Real.add_one_le_exp s
    have hSq := pow_le_pow_left₀ (show 0 ≤ s + 1 by linarith only [hs]) he 2
    rw [← hExp2] at hSq
    nlinarith only [hSq, sq_nonneg (s - 3)]
  · rw [abs_of_neg (lt_of_not_ge hs)]
    nlinarith only [Real.exp_pos (2 * s)]

theorem shallow_compression_tail_decay {ω w s : ℝ} (hω : 0 ≤ ω) (hw : 0 ≤ w)
    (hs : shallowCompressionWidth ω w ≤ s) :
    18 * Real.exp (ω + s - Real.exp (2 * s) / 4) ≤ Real.exp (-w) * Real.exp (-s) := by
  have hArg : 0 < 1 + ω + w := by positivity
  have hLog : 0 ≤ Real.log (1 + ω + w) := Real.log_nonneg (by linarith only [hω, hw])
  have hs32 : 32 ≤ s := by dsimp only [shallowCompressionWidth] at hs; linarith only [hs, hLog]
  have hArgBound : 64 + Real.log (1 + ω + w) ≤ 2 * s := by
    dsimp only [shallowCompressionWidth] at hs
    linarith only [hs]
  have hExpBound : Real.exp 64 * (1 + ω + w) ≤ Real.exp (2 * s) := by
    have hh := Real.exp_le_exp.mpr hArgBound
    rwa [Real.exp_add, Real.exp_log hArg] at hh
  have h64 : 8 ≤ Real.exp 64 := by have hh := Real.add_one_le_exp (64 : ℝ); linarith only [hh]
  have hCharge : ω + w ≤ Real.exp (2 * s) / 8 := by
    have hh := mul_le_mul_of_nonneg_right h64 hArg.le
    nlinarith only [hh, hExpBound]
  have hExp2 : Real.exp (2 * s) = (Real.exp s) ^ 2 := by
    rw [show 2 * s = s + s by ring, Real.exp_add, pow_two]
  have he := Real.add_one_le_exp s
  have hSq := pow_le_pow_left₀ (show 0 ≤ s + 1 by linarith only [hs32]) he 2
  rw [← hExp2] at hSq
  have hPoly : 8 * (2 * s + 17) ≤ (s + 1) ^ 2 := by
    nlinarith only [hs32, sq_nonneg (s - 32)]
  have hLog18 : Real.log 18 ≤ 17 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 18)
    norm_num at hh
    exact hh
  have hGrowth : 2 * s + Real.log 18 ≤ Real.exp (2 * s) / 8 := by
    linarith only [hSq, hPoly, hLog18]
  calc
    _ = Real.exp (Real.log 18 + (ω + s - Real.exp (2 * s) / 4)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 18)]
    _ ≤ Real.exp (-w + -s) := Real.exp_le_exp.mpr (by linarith only [hCharge, hGrowth])
    _ = _ := Real.exp_add _ _

theorem deep_compression_tail_decay {q : ℕ} {C ω w t : ℝ}
    (hC : 1 ≤ C) (ht : deepCompressionWidth q C ω w ≤ t) :
    C * Real.exp ω * Real.exp (-(2 * (q : ℝ) + 3) * t) ≤ Real.exp (-w) * Real.exp (-t) := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hDen : 0 < 2 * (q : ℝ) + 2 := by positivity
  have hHeight : ω + w + Real.log C ≤ t * (2 * (q : ℝ) + 2) :=
    (div_le_iff₀ hDen).mp ((le_max_right _ _).trans ht)
  calc
    _ = Real.exp (Real.log C) * Real.exp ω * Real.exp (-(2 * (q : ℝ) + 3) * t) := by rw [Real.exp_log hCpos]
    _ = Real.exp (Real.log C + ω + (-(2 * (q : ℝ) + 3) * t)) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (-w + -t) := Real.exp_le_exp.mpr (by nlinarith only [hHeight])
    _ = _ := Real.exp_add _ _

end KacSecondMomentLimitSet
