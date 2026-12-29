import KacFiniteMomentLimitSet.FiniteExponentFilterBounds

set_option autoImplicit false

namespace KacFiniteMomentLimitSet

theorem filter_amplitude_ratio (E : Finset ℕ) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    filterAmplitudeScale E R / (filterAmplitudeScale E R * (δ / (δ + 2 * R)) ^ E.card) =
      ((δ + 2 * R) / δ) ^ E.card := by
  have hA := filterAmplitudeScale_pos E hR
  have hDen : 0 < δ + 2 * R := by positivity
  rw [div_mul_eq_div_mul_one_div, div_self hA.ne', one_mul, ← one_div_pow, one_div_div]

theorem filter_amplitude_ratio_le_power (E : Finset ℕ) {R δ h C : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hRatio : (δ + 2 * R) / δ ≤ C * h) :
    filterAmplitudeScale E R / (filterAmplitudeScale E R * (δ / (δ + 2 * R)) ^ E.card) ≤ (C * h) ^ E.card := by
  rw [filter_amplitude_ratio E hR hδ]
  exact pow_le_pow_left₀ (div_nonneg (by positivity) hδ.le) hRatio _

theorem admissible_power_loss_bound {k : ℕ} {C h ε : ℝ}
    (hC : 1 ≤ C) (hh : 1 ≤ h) (hLoss : (k : ℝ) * Real.log (Real.exp 1 + h) ≤ ε * h) :
    (C * h) ^ k ≤ Real.exp ((Real.log C + 1) * ε * h) := by
  have hCPos : 0 < C := zero_lt_one.trans_le hC
  have hhPos : 0 < h := zero_lt_one.trans_le hh
  have hLogC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hLogH : Real.log h ≤ Real.log (Real.exp 1 + h) := Real.log_le_log hhPos (by linarith only [Real.exp_pos (1 : ℝ)])
  have hLogOne : 1 ≤ Real.log (Real.exp 1 + h) := by
    calc
      _ = Real.log (Real.exp 1) := (Real.log_exp (1 : ℝ)).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) (by linarith only [hhPos])
  have hLog : Real.log (C * h) ≤ (Real.log C + 1) * Real.log (Real.exp 1 + h) := by
    rw [Real.log_mul hCPos.ne' hhPos.ne']
    have h := mul_le_mul_of_nonneg_left hLogOne hLogC
    nlinarith only [h, hLogH]
  calc
    _ = Real.exp ((k : ℝ) * Real.log (C * h)) := by rw [Real.exp_nat_mul, Real.exp_log (mul_pos hCPos hhPos)]
    _ ≤ Real.exp ((Real.log C + 1) * ε * h) := by
      apply Real.exp_le_exp.mpr
      have h₁ := mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg k)
      have h₂ := mul_le_mul_of_nonneg_left hLoss (show 0 ≤ Real.log C + 1 by positivity)
      nlinarith only [h₁, h₂]

end KacFiniteMomentLimitSet
