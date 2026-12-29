import KacFiniteMomentLimitSet.FilteredLowDerivativeTail
import KacFiniteMomentLimitSet.FilteredHighDerivativeKernel

set_option autoImplicit false

open KacLimitSet2611

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1200000 in
theorem filtered_low_weight_radius_large_index
    (E F : Finset ℕ) {t R ℓ H : ℝ} (ht : 0 < t) (htOne : t ≤ 1)
    (hR : 0 < R) (hℓ : 0 < ℓ) (hStep : 1 / 2 ≤ t * ℓ)
    (hH : 0 ≤ H) {q : ℕ} (hOrder : 2 * (q : ℝ) ≤ H)
    (hS : 0 < filteredLogDerivativeScale (finiteExponentFilter E) F t q)
    (hSlope : (E.card : ℝ) / R ≤ t / 8)
    (hScale : Real.sqrt ℓ * filterAmplitudeScale E R * kacLogDerivativePeak q ≤
      t ^ q * filteredLogDerivativeScale (finiteExponentFilter E) F t q * Real.exp (H / 8))
    (i : ℕ) (hIndex : 8 * H ≤ t * (i : ℝ)) :
    Real.sqrt ((i : ℝ) + 1) * |filteredNormalizedDerivativeWeight E F t q i| ≤
      4 * Real.exp (-t * (i : ℝ) / 8) := by
  have hLow := filtered_low_weight_large_index E F ht hR hℓ hStep hH hOrder hS hSlope hScale i hIndex
  have hSqrt := sqrt_nat_succ_le_scaled_exponential (half_pos ht) (show t / 2 ≤ 1 by linarith only [htOne]) i
  have hSqrt' : Real.sqrt ((i : ℝ) + 1) ≤ Real.sqrt (4 / t) * Real.exp (t * (i : ℝ) / 8) := by
    convert hSqrt using 1
    congr 1
    · congr 1
      field_simp
      <;> norm_num
    · congr 1
      ring
  have hProd : Real.sqrt (4 / t) * Real.sqrt (2 * t) = Real.sqrt 8 := by
    rw [← Real.sqrt_mul' _ (show 0 ≤ 2 * t by positivity)]
    congr 1
    field_simp
    <;> norm_num
  have hEight : Real.sqrt (8 : ℝ) ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  calc
    _ ≤ (Real.sqrt (4 / t) * Real.exp (t * (i : ℝ) / 8)) *
        (Real.sqrt (2 * t) * Real.exp (-t * (i : ℝ) / 4)) :=
      mul_le_mul hSqrt' hLow (abs_nonneg _) (by positivity)
    _ = Real.sqrt 8 * Real.exp (-t * (i : ℝ) / 8) := by
      rw [mul_mul_mul_comm, hProd, ← Real.exp_add]
      congr 1
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hEight (Real.exp_pos _).le

end KacFiniteMomentLimitSet
