import Mathlib

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem exists_exp_dominates_shifted_power {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) (n : ℕ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ v : ℝ, H ≤ v → K * (1 + v) ^ n ≤ Real.exp (δ * v) := by
  have hLimit := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) δ hδ).const_mul (K * 2 ^ n)
  have hSmall : ∀ᶠ v : ℝ in atTop, (K * 2 ^ n) * (v ^ n * Real.exp (-δ * v)) ≤ 1 := by
    simpa only [Real.rpow_natCast, mul_zero] using hLimit.eventually
      (eventually_le_nhds (by simp : (K * 2 ^ n) * 0 < (1 : ℝ)))
  obtain ⟨H, hH⟩ := eventually_atTop.mp hSmall
  refine ⟨max 1 H, le_max_left _ _, ?_⟩
  intro v hv
  have hvOne : 1 ≤ v := (le_max_left _ _).trans hv
  have hvPos : 0 < v := zero_lt_one.trans_le hvOne
  have hPow : (1 + v) ^ n ≤ (2 * v) ^ n := pow_le_pow_left₀ (by positivity) (by linarith only [hvOne]) n
  have hProduct : (K * (1 + v) ^ n) * Real.exp (-δ * v) ≤ 1 := by
    calc
      _ ≤ (K * (2 * v) ^ n) * Real.exp (-δ * v) := by gcongr
      _ = (K * 2 ^ n) * (v ^ n * Real.exp (-δ * v)) := by rw [mul_pow]; ring
      _ ≤ 1 := hH v ((le_max_right _ _).trans hv)
  calc
    _ = ((K * (1 + v) ^ n) * Real.exp (-δ * v)) * Real.exp (δ * v) := by
      rw [mul_assoc, ← Real.exp_add, show -δ * v + δ * v = 0 by ring, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp (δ * v) := mul_le_mul_of_nonneg_right hProduct (Real.exp_pos _).le
    _ = _ := one_mul _

end KacFiniteMomentLimitSet
