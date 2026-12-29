import KacFiniteMomentLimitSet.FilteredKernelRadius
import KacFiniteMomentLimitSet.FilteredKernelSmallIndex
import KacFiniteMomentLimitSet.ShortKernelLogDecay

set_option autoImplicit false

open KacLimitSet2611

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1200000 in
theorem filtered_high_kernel_log_localization
    (E F : Finset ℕ) {t R ℓ θ : ℝ} (ht : 0 < t) (htSmall : t ≤ 1 / 8)
    (hR : 0 < R) (hℓ : 0 < ℓ) (hStep : 1 / 2 ≤ t * ℓ)
    {h q : ℕ} (hq : 0 < q) (hqh : 2 * q ≤ h)
    (hS : 0 < filteredLogDerivativeScale (finiteExponentFilter E) F t q)
    (hSlope : (E.card : ℝ) / R ≤ t / 8) (hθ : θ ≤ 1 / 8)
    (hScale : Real.sqrt ℓ * filterAmplitudeScale E R * kacLogDerivativePeak q ≤
      t ^ q * filteredLogDerivativeScale (finiteExponentFilter E) F t q * Real.exp (θ * (h : ℝ)))
    (i : ℕ) (z : ℂ) (hz : 7 * t / 8 ≤ z.re) :
    Real.sqrt ((i : ℝ) + 1) * ‖filteredHighDerivativeKernel E F t h q i z‖ ≤
      (2 * ((h : ℝ) + 1)) * Real.exp (-((h : ℝ) / 4) *
        (1 + |Real.log (t * ((i : ℝ) + 1) / (h : ℝ))|)) := by
  have hh : 0 < h := by omega
  have hhReal : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  have hhPos : 0 < (h : ℝ) := Nat.cast_pos.mpr hh
  let x := t * ((i : ℝ) + 1) / (h : ℝ)
  have hx : 0 < x := by dsimp only [x]; positivity
  by_cases hxOne : x ≤ 1
  · have hSmall : t * ((i : ℝ) + 1) ≤ (h : ℝ) := by
      have h := (div_le_iff₀ hhPos).mp hxOne
      simpa only [one_mul] using h
    have hLow := filtered_high_kernel_small_index E F ht hR hℓ hStep hq hqh hS hSlope hScale i z
      (by linarith only [hz, ht]) hSmall
    have hLog := short_kernel_low_log_decay hθ hx hxOne hLow
    have hPoly : Real.sqrt (2 * (h : ℝ)) ≤ 2 * ((h : ℝ) + 1) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      nlinarith only [Nat.cast_nonneg (α := ℝ) h, sq_nonneg (h : ℝ)]
    exact hLog.trans (mul_le_mul_of_nonneg_right hPoly (Real.exp_pos _).le)
  · have hHigh := filtered_high_kernel_radius_decay E F ht htSmall hR hℓ hStep hq hqh hS hSlope hScale i z hz
    have hLink : (h : ℝ) * x = t * (i : ℝ) + t := by
      dsimp only [x]
      field_simp [hhPos.ne']
      <;> ring
    have hLog := short_kernel_high_log_decay hhReal hθ (htSmall.trans (by norm_num))
      (le_of_not_ge hxOne) hLink (by simpa only [neg_mul] using hHigh)
    exact hLog.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hhReal]) (Real.exp_pos _).le)

end KacFiniteMomentLimitSet
