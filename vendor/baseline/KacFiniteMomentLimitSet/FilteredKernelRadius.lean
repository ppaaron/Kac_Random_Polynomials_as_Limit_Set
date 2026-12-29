import KacFiniteMomentLimitSet.FilteredHighDerivativeKernel
import KacFiniteMomentLimitSet.ShortCellFilteredPeakGain

set_option autoImplicit false

open KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem sqrt_weight_high_kernel_le_peak {t : ℝ} (ht : 0 < t) (htOne : t ≤ 1) (h i : ℕ) :
    Real.sqrt ((i : ℝ) + 1) * kacLogDerivativeWeight (3 * t / 4) h i ≤
      (Real.sqrt (2 / t) * (kacLogDerivativePeak h / (t / 4) ^ h)) * Real.exp (-t * (i : ℝ) / 4) := by
  have hWeight : kacLogDerivativeWeight (t / 4) h i ≤ kacLogDerivativePeak h / (t / 4) ^ h := by
    apply (le_div_iff₀ (pow_pos (div_pos ht (by norm_num)) h)).mpr
    have hPeak := pow_mul_exp_neg_le_logDerivativePeak (mul_nonneg (show 0 ≤ t / 4 by positivity) (Nat.cast_nonneg i)) h
    simpa only [kacLogDerivativeWeight, mul_pow, neg_mul, mul_neg, mul_assoc, mul_left_comm, mul_comm] using hPeak
  have hExp : Real.exp (t * (i : ℝ) / 4) * Real.exp (-(3 * t / 4) * (i : ℝ)) =
      Real.exp (-(t / 4) * (i : ℝ)) * Real.exp (-t * (i : ℝ) / 4) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ (Real.sqrt (2 / t) * Real.exp (t * (i : ℝ) / 4)) * kacLogDerivativeWeight (3 * t / 4) h i :=
      mul_le_mul_of_nonneg_right (sqrt_nat_succ_le_scaled_exponential ht htOne i)
        (by unfold kacLogDerivativeWeight; positivity)
    _ = (Real.sqrt (2 / t) * kacLogDerivativeWeight (t / 4) h i) * Real.exp (-t * (i : ℝ) / 4) := by
      unfold kacLogDerivativeWeight
      calc
        _ = (Real.sqrt (2 / t) * (i : ℝ) ^ h) *
          (Real.exp (t * (i : ℝ) / 4) * Real.exp (-(3 * t / 4) * (i : ℝ))) := by ring
        _ = _ := by rw [hExp]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hWeight (Real.sqrt_nonneg _)) (Real.exp_pos _).le

set_option maxHeartbeats 1400000 in
theorem filtered_high_kernel_radius_decay
    (E F : Finset ℕ) {t R ℓ θ : ℝ} (ht : 0 < t) (htSmall : t ≤ 1 / 8)
    (hR : 0 < R) (hℓ : 0 < ℓ) (hStep : 1 / 2 ≤ t * ℓ)
    {h q : ℕ} (hq : 0 < q) (hqh : 2 * q ≤ h)
    (hS : 0 < filteredLogDerivativeScale (finiteExponentFilter E) F t q)
    (hSlope : (E.card : ℝ) / R ≤ t / 8)
    (hScale : Real.sqrt ℓ * filterAmplitudeScale E R * kacLogDerivativePeak q ≤
      t ^ q * filteredLogDerivativeScale (finiteExponentFilter E) F t q * Real.exp (θ * (h : ℝ)))
    (i : ℕ) (z : ℂ) (hz : 7 * t / 8 ≤ z.re) :
    Real.sqrt ((i : ℝ) + 1) * ‖filteredHighDerivativeKernel E F t h q i z‖ ≤
      2 * Real.exp (θ * (h : ℝ)) * (1 / 4 : ℝ) ^ h * Real.exp (-t * (i : ℝ) / 4) := by
  let A := filterAmplitudeScale E R
  let S := filteredLogDerivativeScale (finiteExponentFilter E) F t q
  let C := shortLogDerivativeFactor t h q S
  have hA : 0 < A := filterAmplitudeScale_pos E hR
  have hC : 0 < C := shortLogDerivativeFactor_pos ht hS h q
  have hGain := short_cell_filtered_peak_gain ht hℓ hStep hA hS hq hqh hScale
  have hGain' : A * C * (kacLogDerivativePeak h / (t / 4) ^ h) ≤
      Real.sqrt (2 * t) * Real.exp (θ * (h : ℝ)) * (1 / 4 : ℝ) ^ h := by
    convert hGain using 1
    dsimp only [C, shortLogDerivativeFactor]
    ring
  have hSqrt : Real.sqrt (2 / t) * Real.sqrt (2 * t) = 2 := by
    rw [← Real.sqrt_mul' _ (show 0 ≤ 2 * t by positivity)]
    rw [show (2 / t) * (2 * t) = (4 : ℝ) by field_simp; norm_num]
    norm_num
  calc
    _ ≤ Real.sqrt ((i : ℝ) + 1) * (A * C * kacLogDerivativeWeight (3 * t / 4) h i) :=
      mul_le_mul_of_nonneg_left (filteredHighDerivativeKernel_growth_bound E F ht hR h q i hS hSlope z hz)
        (Real.sqrt_nonneg _)
    _ = (A * C) * (Real.sqrt ((i : ℝ) + 1) * kacLogDerivativeWeight (3 * t / 4) h i) := by ring
    _ ≤ (A * C) * ((Real.sqrt (2 / t) * (kacLogDerivativePeak h / (t / 4) ^ h)) *
        Real.exp (-t * (i : ℝ) / 4)) :=
      mul_le_mul_of_nonneg_left (sqrt_weight_high_kernel_le_peak ht (htSmall.trans (by norm_num)) h i)
        (mul_nonneg hA.le hC.le)
    _ = (Real.sqrt (2 / t) * (A * C * (kacLogDerivativePeak h / (t / 4) ^ h))) *
        Real.exp (-t * (i : ℝ) / 4) := by ring
    _ ≤ (Real.sqrt (2 / t) * (Real.sqrt (2 * t) * Real.exp (θ * (h : ℝ)) * (1 / 4 : ℝ) ^ h)) *
        Real.exp (-t * (i : ℝ) / 4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGain' (Real.sqrt_nonneg _)) (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← mul_assoc, hSqrt]

end KacFiniteMomentLimitSet
