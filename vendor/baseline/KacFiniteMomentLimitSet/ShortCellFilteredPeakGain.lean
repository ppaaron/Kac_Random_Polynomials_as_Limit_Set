import KacFiniteMomentLimitSet.ShortCellFilteredFactorialGain

set_option autoImplicit false

open KacLimitSet2611

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1200000 in
theorem short_cell_filtered_peak_gain
    {t ℓ A S θ : ℝ} (ht : 0 < t) (hℓ : 0 < ℓ) (hStep : 1 / 2 ≤ t * ℓ)
    (hA : 0 < A) (hS : 0 < S) {q h : ℕ} (hq : 0 < q) (hqh : 2 * q ≤ h)
    (hScale : Real.sqrt ℓ * A * kacLogDerivativePeak q ≤ t ^ q * S * Real.exp (θ * (h : ℝ))) :
    A * (kacLogDerivativePeak h / (t / 4) ^ h) * (t / 1024) ^ (h - q) /
      ((h - q).factorial : ℝ) / S ≤
        Real.sqrt (2 * t) * Real.exp (θ * (h : ℝ)) * (1 / 4 : ℝ) ^ h := by
  have hh : 0 < h := by omega
  have hhReal : 0 < (h : ℝ) := Nat.cast_pos.mpr hh
  let N := Real.sqrt (16 * (h : ℝ) / t)
  have hN : 0 < N := by dsimp only [N]; positivity
  have hEnvelope : kacLogDerivativeEnvelope (t / 2) h =
      N * kacLogDerivativePeak h / (t / 2) ^ h := by
    unfold kacLogDerivativeEnvelope
    rw [show 8 * (h : ℝ) / (t / 2) = 16 * (h : ℝ) / t by field_simp; ring]
  have hPeak : kacLogDerivativePeak h / (t / 4) ^ h =
      kacLogDerivativeEnvelope (t / 2) h * (2 : ℝ) ^ h / N := by
    rw [hEnvelope, show t / 4 = (t / 2) / 2 by ring, div_pow]
    field_simp [hN.ne', pow_ne_zero h (half_pos ht).ne']
  have hSqrt : N * Real.sqrt (2 * t) = Real.sqrt (32 * (h : ℝ)) := by
    dsimp only [N]
    rw [← Real.sqrt_mul' _ (show 0 ≤ 2 * t by positivity)]
    congr 1
    field_simp
    <;> ring
  have hGain := short_cell_filtered_factorial_gain ht hℓ hStep hA hS hq hqh hScale
  calc
    _ = (A * kacLogDerivativeEnvelope (t / 2) h * (t / 1024) ^ (h - q) /
        ((h - q).factorial : ℝ) / S) * ((2 : ℝ) ^ h / N) := by rw [hPeak]; ring
    _ ≤ (Real.sqrt (32 * (h : ℝ)) * Real.exp (θ * (h : ℝ)) * (1 / 8 : ℝ) ^ h) *
        ((2 : ℝ) ^ h / N) := mul_le_mul_of_nonneg_right hGain (by positivity)
    _ = _ := by
      rw [← hSqrt]
      calc
        _ = (Real.sqrt (2 * t) * Real.exp (θ * (h : ℝ))) * ((1 / 8 : ℝ) ^ h * (2 : ℝ) ^ h) := by
          field_simp [hN.ne']
        _ = _ := by rw [← mul_pow]; norm_num

end KacFiniteMomentLimitSet
