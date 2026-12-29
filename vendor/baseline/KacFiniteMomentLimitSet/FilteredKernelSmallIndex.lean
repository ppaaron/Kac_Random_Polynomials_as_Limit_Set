import KacFiniteMomentLimitSet.FilteredHighDerivativeKernel
import KacFiniteMomentLimitSet.ShortCellFilteredPeakGain

set_option autoImplicit false

open KacLimitSet2611

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1600000 in
theorem filtered_high_kernel_small_index
    (E F : Finset ℕ) {t R ℓ θ : ℝ} (ht : 0 < t)
    (hR : 0 < R) (hℓ : 0 < ℓ) (hStep : 1 / 2 ≤ t * ℓ)
    {h q : ℕ} (hq : 0 < q) (hqh : 2 * q ≤ h)
    (hS : 0 < filteredLogDerivativeScale (finiteExponentFilter E) F t q)
    (hSlope : (E.card : ℝ) / R ≤ t / 8)
    (hScale : Real.sqrt ℓ * filterAmplitudeScale E R * kacLogDerivativePeak q ≤
      t ^ q * filteredLogDerivativeScale (finiteExponentFilter E) F t q * Real.exp (θ * (h : ℝ)))
    (i : ℕ) (z : ℂ) (hz : 0 ≤ z.re) (hSmall : t * ((i : ℝ) + 1) ≤ (h : ℝ)) :
    Real.sqrt ((i : ℝ) + 1) * ‖filteredHighDerivativeKernel E F t h q i z‖ ≤
      Real.sqrt (2 * (h : ℝ)) * Real.exp (θ * (h : ℝ)) * Real.exp ((h : ℝ) / 8) *
        (Real.exp 1 / 16) ^ h * (t * ((i : ℝ) + 1) / (h : ℝ)) ^ h := by
  have hh : 0 < h := by omega
  have hhReal : 0 < (h : ℝ) := Nat.cast_pos.mpr hh
  let A := filterAmplitudeScale E R
  let S := filteredLogDerivativeScale (finiteExponentFilter E) F t q
  let C := shortLogDerivativeFactor t h q S
  let x := t * ((i : ℝ) + 1) / (h : ℝ)
  have hA : 0 < A := filterAmplitudeScale_pos E hR
  have hC : 0 < C := shortLogDerivativeFactor_pos ht hS h q
  have hx : 0 < x := by dsimp only [x]; positivity
  have hPow : ((h : ℝ) / t) ^ h =
      (kacLogDerivativePeak h / (t / 4) ^ h) * (Real.exp 1 / 4) ^ h := by
    unfold kacLogDerivativePeak
    rw [div_pow, div_pow, div_pow, ← Real.exp_nat_mul, mul_one, Real.exp_neg]
    field_simp [pow_ne_zero h ht.ne', (Real.exp_pos (h : ℝ)).ne']
    <;> ring
  have hGain := short_cell_filtered_peak_gain ht hℓ hStep hA hS hq hqh hScale
  have hGain' : A * C * (kacLogDerivativePeak h / (t / 4) ^ h) ≤
      Real.sqrt (2 * t) * Real.exp (θ * (h : ℝ)) * (1 / 4 : ℝ) ^ h := by
    convert hGain using 1
    dsimp only [C, shortLogDerivativeFactor]
    ring
  have hIx : ((h : ℝ) / t) * x = (i : ℝ) + 1 := by
    dsimp only [x]
    field_simp [ht.ne', hhReal.ne']
    <;> ring
  have hIPow : (i : ℝ) ^ h ≤ ((h : ℝ) / t) ^ h * x ^ h := by
    rw [← mul_pow, hIx]
    exact pow_le_pow_left₀ (Nat.cast_nonneg i) (by linarith) h
  have hExpFilter : (E.card : ℝ) * ((i : ℝ) / R) ≤ (h : ℝ) / 8 := by
    have h := mul_le_mul_of_nonneg_right hSlope (Nat.cast_nonneg i)
    rw [div_mul_eq_mul_div, mul_div_assoc] at h
    nlinarith only [h, hSmall, ht.le]
  have hFilter : |(finiteExponentFilter E).eval (i : ℝ)| ≤ A * Real.exp ((h : ℝ) / 8) :=
    (finiteExponentFilter_global_exponential_growth E hR (Nat.cast_nonneg i)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExpFilter) hA.le)
  have hExp : Real.exp (-z.re * (i : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) (Nat.cast_nonneg i))
  have hKernel : ‖filteredHighDerivativeKernel E F t h q i z‖ ≤
      (A * C * ((h : ℝ) / t) ^ h) * x ^ h * Real.exp ((h : ℝ) / 8) := by
    rw [filteredHighDerivativeKernel_norm E F ht h q i hS]
    calc
      _ ≤ (A * Real.exp ((h : ℝ) / 8)) * (((h : ℝ) / t) ^ h * x ^ h) * C * 1 := by
        gcongr
      _ = _ := by ring
  have hSqrt : Real.sqrt ((i : ℝ) + 1) * Real.sqrt (2 * t) ≤ Real.sqrt (2 * (h : ℝ)) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (i : ℝ) + 1), Real.sq_sqrt (by positivity : 0 ≤ 2 * t),
      Real.sq_sqrt (by positivity : 0 ≤ 2 * (h : ℝ))]
    nlinarith only [hSmall]
  calc
    _ ≤ Real.sqrt ((i : ℝ) + 1) * ((A * C * ((h : ℝ) / t) ^ h) * x ^ h * Real.exp ((h : ℝ) / 8)) :=
      mul_le_mul_of_nonneg_left hKernel (Real.sqrt_nonneg _)
    _ = (Real.sqrt ((i : ℝ) + 1) * (A * C * (kacLogDerivativePeak h / (t / 4) ^ h))) *
        ((Real.exp 1 / 4) ^ h * x ^ h * Real.exp ((h : ℝ) / 8)) := by rw [hPow]; ring
    _ ≤ (Real.sqrt ((i : ℝ) + 1) * (Real.sqrt (2 * t) * Real.exp (θ * (h : ℝ)) * (1 / 4 : ℝ) ^ h)) *
        ((Real.exp 1 / 4) ^ h * x ^ h * Real.exp ((h : ℝ) / 8)) := by
      gcongr
    _ = (Real.sqrt ((i : ℝ) + 1) * Real.sqrt (2 * t)) *
        (Real.exp (θ * (h : ℝ)) * Real.exp ((h : ℝ) / 8) * (Real.exp 1 / 16) ^ h * x ^ h) := by
      rw [show Real.exp 1 / 16 = (1 / 4 : ℝ) * (Real.exp 1 / 4) by ring, mul_pow]
      ring
    _ ≤ Real.sqrt (2 * (h : ℝ)) *
        (Real.exp (θ * (h : ℝ)) * Real.exp ((h : ℝ) / 8) * (Real.exp 1 / 16) ^ h * x ^ h) :=
      mul_le_mul_of_nonneg_right hSqrt (by positivity)
    _ = _ := by dsimp only [x]; ring

end KacFiniteMomentLimitSet
