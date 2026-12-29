import KacFiniteMomentLimitSet.FilteredHighDerivativeKernel
import KacFiniteMomentLimitSet.ShortCellFilteredFactorialGain

set_option autoImplicit false

open Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1200000 in
theorem filtered_high_kernel_square_sum
    (E F D : Finset ℕ) {t R ℓ θ : ℝ} (ht : 0 < t) (htSmall : t ≤ 1 / 8)
    (hR : 0 < R) (hℓ : 0 < ℓ) (hStep : 1 / 2 ≤ t * ℓ)
    {h q : ℕ} (hq : 0 < q) (hqh : 2 * q ≤ h)
    (hS : 0 < filteredLogDerivativeScale (finiteExponentFilter E) F t q)
    (hSlope : (E.card : ℝ) / R ≤ t / 8)
    (hScale : Real.sqrt ℓ * filterAmplitudeScale E R * kacLogDerivativePeak q ≤
      t ^ q * filteredLogDerivativeScale (finiteExponentFilter E) F t q * Real.exp (θ * (h : ℝ)))
    (z : ℂ) (hz : 7 * t / 8 ≤ z.re) :
    (∑ i ∈ D, ‖filteredHighDerivativeKernel E F t h q i z‖ ^ 2) ≤
      (Real.sqrt (32 * (h : ℝ)) * Real.exp (θ * (h : ℝ)) * (1 / 8 : ℝ) ^ h) ^ 2 := by
  let A := filterAmplitudeScale E R
  let S := filteredLogDerivativeScale (finiteExponentFilter E) F t q
  let K := A * shortLogDerivativeFactor t h q S
  have hA : 0 < A := filterAmplitudeScale_pos E hR
  have hK : 0 < K := mul_pos hA (shortLogDerivativeFactor_pos ht hS h q)
  have hh : 0 < h := by omega
  have hWeights := sum_sq_logDerivativeWeight_le_envelope (half_pos ht)
    (show t / 2 ≤ 1 by linarith only [htSmall]) (show t / 2 ≤ 3 * t / 4 by linarith only [ht]) hh D
  have hGain := short_cell_filtered_factorial_gain ht hℓ hStep hA hS hq hqh hScale
  have hGain' : K * kacLogDerivativeEnvelope (t / 2) h ≤
      Real.sqrt (32 * (h : ℝ)) * Real.exp (θ * (h : ℝ)) * (1 / 8 : ℝ) ^ h := by
    convert hGain using 1
    dsimp only [K, shortLogDerivativeFactor]
    ring
  calc
    _ ≤ ∑ i ∈ D, (K * kacLogDerivativeWeight (3 * t / 4) h i) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact pow_le_pow_left₀ (norm_nonneg _)
        (filteredHighDerivativeKernel_growth_bound E F ht hR h q i hS hSlope z hz) 2
    _ = K ^ 2 * ∑ i ∈ D, (kacLogDerivativeWeight (3 * t / 4) h i) ^ 2 := by
      simp only [mul_pow, Finset.mul_sum]
    _ ≤ K ^ 2 * (kacLogDerivativeEnvelope (t / 2) h) ^ 2 :=
      mul_le_mul_of_nonneg_left hWeights (sq_nonneg _)
    _ = (K * kacLogDerivativeEnvelope (t / 2) h) ^ 2 := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hK.le (kacLogDerivativeEnvelope_pos (half_pos ht) hh).le) hGain' 2

end KacFiniteMomentLimitSet
