import KacFiniteMomentLimitSet.FilterAmplitudeLoss
import KacLimitSet2611.KacOriginJetGeometry

set_option autoImplicit false

open KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem lattice_filter_amplitude_ratio {t h b : ℝ}
    (ht : 0 < t) (htSmall : t ≤ 1 / 8) (hh : 1 ≤ h) (hb : 0 < b) :
    let ℓ := ⌊t⁻¹⌋₊
    ((ℓ : ℝ) + 2 * (b * h / t)) / (ℓ : ℝ) ≤ (1 + 4 * b) * h := by
  dsimp only
  let ℓ := ⌊t⁻¹⌋₊
  have hStep : 1 / 2 ≤ t * (ℓ : ℝ) := (kacOriginJet_lattice_scales ht htSmall).2.1.1
  have hℓ : 0 < (ℓ : ℝ) := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hStep) ht.le
  apply (div_le_iff₀ hℓ).mpr
  have hB := mul_le_mul_of_nonneg_left hStep (show 0 ≤ 4 * b * h by positivity)
  have hBh : 2 * (b * h) ≤ (4 * b * h) * (t * (ℓ : ℝ)) := by nlinarith only [hB]
  have hR : 2 * (b * h / t) ≤ (4 * b * h) * (ℓ : ℝ) := by
    apply (mul_le_mul_iff_left₀ ht).mp
    calc
      _ = 2 * (b * h) := by field_simp
      _ ≤ (4 * b * h) * (t * (ℓ : ℝ)) := hBh
      _ = _ := by ring
  have hℓH := mul_le_mul_of_nonneg_right hh hℓ.le
  nlinarith only [hR, hℓH]

theorem admissible_filter_cell_quadratic_loss {a ε h : ℝ} {k q : ℕ}
    (ha : 0 < a) (hε : 0 < ε) (hh : 1 ≤ h) (hLarge : 3 ≤ ε * h)
    (hq : a * h ≤ (q : ℝ))
    (hLoss : (k : ℝ) * Real.log (Real.exp 1 + h) ≤ ε * h) :
    (4 * (k : ℝ) + 3) ^ 2 / (q : ℝ) ≤ (25 * ε ^ 2 / a) * h := by
  have hhPos : 0 < h := zero_lt_one.trans_le hh
  have hqPos : 0 < (q : ℝ) := (mul_pos ha hhPos).trans_le hq
  have hLog : 1 ≤ Real.log (Real.exp 1 + h) := by
    calc
      _ = Real.log (Real.exp 1) := (Real.log_exp (1 : ℝ)).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) (by linarith only [hhPos])
  have hKLog : (k : ℝ) ≤ (k : ℝ) * Real.log (Real.exp 1 + h) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg k)
  have hK : (k : ℝ) ≤ ε * h := hKLog.trans hLoss
  have hH : 4 * (k : ℝ) + 3 ≤ 5 * ε * h := by nlinarith only [hK, hLarge]
  have hSq := pow_le_pow_left₀ (show 0 ≤ 4 * (k : ℝ) + 3 by positivity) hH 2
  have hMul := mul_le_mul_of_nonneg_left hq (show 0 ≤ (25 * ε ^ 2 / a) * h by positivity)
  apply (div_le_iff₀ hqPos).mpr
  calc
    _ ≤ (5 * ε * h) ^ 2 := hSq
    _ = ((25 * ε ^ 2 / a) * h) * (a * h) := by field_simp; ring
    _ ≤ _ := hMul

end KacFiniteMomentLimitSet
