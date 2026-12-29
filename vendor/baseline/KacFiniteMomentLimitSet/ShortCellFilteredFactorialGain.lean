import KacLimitSet2611.KacShortIntervalJetGain

set_option autoImplicit false

open KacLimitSet2611

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1600000 in
theorem short_cell_filtered_factorial_gain
    {t ℓ A S θ : ℝ} (ht : 0 < t) (hℓ : 0 < ℓ) (hStep : 1 / 2 ≤ t * ℓ)
    (hA : 0 < A) (hS : 0 < S) {q h : ℕ} (hq : 0 < q) (hqh : 2 * q ≤ h)
    (hScale : Real.sqrt ℓ * A * kacLogDerivativePeak q ≤ t ^ q * S * Real.exp (θ * (h : ℝ))) :
    A * kacLogDerivativeEnvelope (t / 2) h * (t / 1024) ^ (h - q) /
      ((h - q).factorial : ℝ) / S ≤
        Real.sqrt (32 * (h : ℝ)) * Real.exp (θ * (h : ℝ)) * (1 / 8 : ℝ) ^ h := by
  let v := h - q
  let P := kacLogDerivativePeak q
  let Q := kacLogDerivativePeak h
  let N := Real.sqrt (16 * (h : ℝ) / t)
  have hv : 0 < v := by dsimp only [v]; omega
  have hqle : q ≤ h := by omega
  have hh : 0 < h := hq.trans_le hqle
  have hhReal : 0 < (h : ℝ) := Nat.cast_pos.mpr hh
  have hEq : q + v = h := Nat.add_sub_of_le hqle
  have hP : 0 < P := kacLogDerivativePeak_pos q
  have hQ : 0 < Q := kacLogDerivativePeak_pos h
  have hFact : 0 < (v.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos v)
  have hRoot : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓ
  have hRatio : A / S ≤ t ^ q * Real.exp (θ * (h : ℝ)) / (Real.sqrt ℓ * P) := by
    apply (div_le_div_iff₀ hS (mul_pos hRoot hP)).mpr
    change A * (Real.sqrt ℓ * P) ≤ (t ^ q * Real.exp (θ * (h : ℝ))) * S
    nlinarith only [hScale]
  have hPeak : Q / ((v.factorial : ℝ) * P) ≤ (2 : ℝ) ^ h := by
    have h := kacLogDerivativePeak_add_le_two_pow_mul q v hq hv
    rw [hEq] at h
    have h' := h.trans (mul_le_mul_of_nonneg_left (kacLogDerivativePeak_le_factorial hv) (by positivity))
    exact (div_le_iff₀ (mul_pos hFact hP)).mpr (by nlinarith only [h'])
  have hPow : (1 / 1024 : ℝ) ^ v ≤ (1 / 32 : ℝ) ^ h := by
    rw [show (1 / 1024 : ℝ) = (1 / 32 : ℝ) ^ 2 by norm_num, ← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp only [v]; omega)
  have hN : N / Real.sqrt ℓ ≤ Real.sqrt (32 * (h : ℝ)) := by
    apply (div_le_iff₀ hRoot).mpr
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    dsimp only [N]
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 16 * (h : ℝ) / t),
      Real.sq_sqrt (by positivity : 0 ≤ 32 * (h : ℝ)), Real.sq_sqrt hℓ.le]
    apply (div_le_iff₀ ht).mpr
    have hMul := mul_le_mul_of_nonneg_left hStep (show 0 ≤ 32 * (h : ℝ) by positivity)
    nlinarith only [hMul]
  have hScalePow : t ^ h = t ^ q * t ^ v := by rw [← pow_add, hEq]
  have hEnvelope : kacLogDerivativeEnvelope (t / 2) h = N * Q / (t / 2) ^ h := by
    dsimp only [kacLogDerivativeEnvelope, N, Q]
    rw [show 8 * (h : ℝ) / (t / 2) = 16 * (h : ℝ) / t by field_simp; ring]
  calc
    _ = (A / S) * (kacLogDerivativeEnvelope (t / 2) h * (t / 1024) ^ v / (v.factorial : ℝ)) := by ring
    _ ≤ (t ^ q * Real.exp (θ * (h : ℝ)) / (Real.sqrt ℓ * P)) *
        (kacLogDerivativeEnvelope (t / 2) h * (t / 1024) ^ v / (v.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right hRatio (by
        have hE := kacLogDerivativeEnvelope_pos (half_pos ht) hh
        positivity)
    _ = (N / Real.sqrt ℓ) * Real.exp (θ * (h : ℝ)) * (1 / 1024 : ℝ) ^ v *
        ((2 : ℝ) ^ h) * (Q / ((v.factorial : ℝ) * P)) := by
      rw [hEnvelope, div_pow, div_pow, div_pow, hScalePow]
      field_simp [hRoot.ne', hP.ne', hFact.ne', pow_ne_zero q ht.ne', pow_ne_zero v ht.ne']
      <;> ring
    _ ≤ Real.sqrt (32 * (h : ℝ)) * Real.exp (θ * (h : ℝ)) * (1 / 32 : ℝ) ^ h *
        ((2 : ℝ) ^ h) * ((2 : ℝ) ^ h) := by
      apply mul_le_mul _ hPeak (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le) hPow (by positivity) (by positivity)
    _ = _ := by
      rw [show Real.sqrt (32 * (h : ℝ)) * Real.exp (θ * (h : ℝ)) * (1 / 32 : ℝ) ^ h *
          (2 : ℝ) ^ h * (2 : ℝ) ^ h =
        (Real.sqrt (32 * (h : ℝ)) * Real.exp (θ * (h : ℝ))) *
          ((1 / 32 : ℝ) ^ h * (2 : ℝ) ^ h * (2 : ℝ) ^ h) by ring,
        ← mul_pow, ← mul_pow]
      norm_num

end KacFiniteMomentLimitSet
