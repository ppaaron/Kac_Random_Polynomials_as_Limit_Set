import KacFiniteMomentLimitSet.CountPowerExponential

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem count_log_moment_factor_bound {M : ℝ} (hM : 0 ≤ M) (K : ℝ) (m : ℕ) :
    (2 : ℝ) ^ m * ((1 + M) * (8 : ℝ) ^ m * (m.factorial : ℝ) + (K * (m : ℝ)) ^ m) ≤
      (1 + M) * (16 * (m : ℝ)) ^ m + (2 * K * (m : ℝ)) ^ m := by
  have hFact : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  calc
    _ ≤ (2 : ℝ) ^ m * ((1 + M) * (8 : ℝ) ^ m * (m : ℝ) ^ m + (K * (m : ℝ)) ^ m) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hFact (by positivity)) (le_refl _)) (by positivity)
    _ = _ := by
      rw [show (16 : ℝ) = 2 * 8 by norm_num]
      simp only [mul_pow]
      ring

theorem eventually_count_log_moment_budget {κ C K M η : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hC : 0 < C) (hK : 0 < K) (hM : 0 ≤ M) (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop, ∀ m : ℕ, (m : ℝ) ≤ C * (1 + T ^ κ) →
      (2 : ℝ) ^ m * ((1 + M) * (8 : ℝ) ^ m * (m.factorial : ℝ) + (K * (m : ℝ)) ^ m) ≤
        Real.exp (η * T) := by
  have hOne := eventually_sublinear_count_power_budget (K := 16) (η := η / 3) hκ hκ₁ hC
    (by norm_num) (by positivity)
  have hTwo := eventually_sublinear_count_power_budget (K := 2 * K) (η := η / 3) hκ hκ₁ hC
    (by positivity) (by positivity)
  have hConst := eventually_stretched_exp_linear_lower (κ := 1) (L := 2 * η / 3)
    (by norm_num) (by positivity) (M + 2)
  simp only [Real.rpow_one] at hConst
  filter_upwards [hOne, hTwo, hConst, eventually_ge_atTop (1 : ℝ)] with T hOne hTwo hConst hT
  intro m hm
  have hCoefficient : M + 2 ≤ Real.exp ((2 * η / 3) * T) := by
    have hMul := mul_le_mul_of_nonneg_left hT (by linarith only [hM] : 0 ≤ M + 2)
    exact (show M + 2 ≤ (M + 2) * T by simpa only [mul_one] using hMul).trans hConst
  calc
    _ ≤ (1 + M) * (16 * (m : ℝ)) ^ m + (2 * K * (m : ℝ)) ^ m := count_log_moment_factor_bound hM K m
    _ ≤ (1 + M) * Real.exp ((η / 3) * T) + Real.exp ((η / 3) * T) :=
      add_le_add (mul_le_mul_of_nonneg_left (hOne m hm) (by linarith only [hM])) (hTwo m hm)
    _ = (M + 2) * Real.exp ((η / 3) * T) := by ring
    _ ≤ Real.exp ((2 * η / 3) * T) * Real.exp ((η / 3) * T) :=
      mul_le_mul_of_nonneg_right hCoefficient (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end KacFiniteMomentLimitSet
