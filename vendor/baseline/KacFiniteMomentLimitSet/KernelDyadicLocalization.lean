import KacFiniteMomentLimitSet.PhysicalDyadicBlocks

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1000000 in
theorem kernel_log_to_dyadic_distance {t H : ℝ} (ht : 0 < t) (hH : 1 ≤ H)
    {u ℓ i : ℕ} (hLo : 1 ≤ t * (2 : ℝ) ^ u) (hHi : t * (2 : ℝ) ^ u ≤ 2)
    (hi : i ∈ physicalDyadicBlock ℓ) :
    H + Real.log 2 * |(ℓ : ℝ) - (u : ℝ)| ≤
      4 * H * (1 + |Real.log (t * ((i : ℝ) + 1) / H)|) := by
  have hHPos : 0 < H := zero_lt_one.trans_le hH
  have hiPos : 0 < (i : ℝ) + 1 := by positivity
  have hTwoPow : 0 < (2 : ℝ) ^ u := by positivity
  obtain ⟨hLogLo, hLogHi⟩ := physicalDyadicBlock_log_bounds hi
  have hBetaLo : 0 ≤ Real.log t + (u : ℝ) * Real.log 2 := by
    have h := Real.log_nonneg hLo
    simpa only [Real.log_mul ht.ne' hTwoPow.ne', Real.log_pow] using h
  have hBetaHi : Real.log t + (u : ℝ) * Real.log 2 ≤ Real.log 2 := by
    have h := Real.log_le_log (mul_pos ht hTwoPow) hHi
    simpa only [Real.log_mul ht.ne' hTwoPow.ne', Real.log_pow] using h
  let δ := (Real.log t + (u : ℝ) * Real.log 2) + (Real.log ((i : ℝ) + 1) - (ℓ : ℝ) * Real.log 2)
  have hδLo : 0 ≤ δ := by dsimp only [δ]; linarith only [hBetaLo, hLogLo]
  have hδHi : δ ≤ 2 * Real.log 2 := by dsimp only [δ]; nlinarith only [hBetaHi, hLogHi]
  have hIdent : ((ℓ : ℝ) - (u : ℝ)) * Real.log 2 =
      Real.log (t * ((i : ℝ) + 1) / H) + Real.log H - δ := by
    rw [Real.log_div (mul_pos ht hiPos).ne' hHPos.ne', Real.log_mul ht.ne' hiPos.ne']
    dsimp only [δ]
    ring
  have hLogH : 0 ≤ Real.log H := Real.log_nonneg hH
  have hLogTwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hAbs : Real.log 2 * |(ℓ : ℝ) - (u : ℝ)| ≤
      |Real.log (t * ((i : ℝ) + 1) / H)| + Real.log H + 2 * Real.log 2 := by
    calc
      _ = |((ℓ : ℝ) - (u : ℝ)) * Real.log 2| := by rw [abs_mul, abs_of_nonneg hLogTwo]; ring
      _ = |Real.log (t * ((i : ℝ) + 1) / H) + Real.log H - δ| := by rw [hIdent]
      _ ≤ |Real.log (t * ((i : ℝ) + 1) / H) + Real.log H| + |δ| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (Real.log (t * ((i : ℝ) + 1) / H) + Real.log H) δ
      _ ≤ (|Real.log (t * ((i : ℝ) + 1) / H)| + |Real.log H|) + |δ| :=
        by have h := abs_add_le (Real.log (t * ((i : ℝ) + 1) / H)) (Real.log H); linarith only [h]
      _ ≤ _ := by rw [abs_of_nonneg hLogH, abs_of_nonneg hδLo]; linarith only [hδHi]
  have hLogHBound := Real.log_le_sub_one_of_pos hHPos
  have hLogTwoBound := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hAbsH := mul_le_mul_of_nonneg_right hH (abs_nonneg (Real.log (t * ((i : ℝ) + 1) / H)))
  nlinarith only [hAbs, hLogHBound, hLogTwoBound, hH, hAbsH,
    abs_nonneg (Real.log (t * ((i : ℝ) + 1) / H))]

theorem kernel_dyadic_radius_from_log_localization {E : Type*} [NormedAddCommGroup E]
    (V : ℕ → E) {t H : ℝ} (ht : 0 < t) (hH : 1 ≤ H)
    {u ℓ : ℕ} (hLo : 1 ≤ t * (2 : ℝ) ^ u) (hHi : t * (2 : ℝ) ^ u ≤ 2)
    (hKernel : ∀ i ∈ physicalDyadicBlock ℓ, Real.sqrt ((i : ℝ) + 1) * ‖V i‖ ≤
      (2 * (H + 1)) * Real.exp (-(H / 4) * (1 + |Real.log (t * ((i : ℝ) + 1) / H)|))) :
    ∀ i ∈ physicalDyadicBlock ℓ, Real.sqrt ((i : ℝ) + 1) * ‖V i‖ ≤
      (2 * (H + 1)) * Real.exp (-(H / 16)) *
        Real.exp (-(Real.log 2 / 16) * |(ℓ : ℝ) - (u : ℝ)|) := by
  intro i hi
  have hDist := kernel_log_to_dyadic_distance ht hH hLo hHi hi
  have hExp : -(H / 4) * (1 + |Real.log (t * ((i : ℝ) + 1) / H)|) ≤
      -(H / 16) + (-(Real.log 2 / 16) * |(ℓ : ℝ) - (u : ℝ)|) := by nlinarith only [hDist]
  calc
    _ ≤ (2 * (H + 1)) * Real.exp (-(H / 4) * (1 + |Real.log (t * ((i : ℝ) + 1) / H)|)) := hKernel i hi
    _ ≤ (2 * (H + 1)) * Real.exp (-(H / 16) + (-(Real.log 2 / 16) * |(ℓ : ℝ) - (u : ℝ)|)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

end KacFiniteMomentLimitSet
