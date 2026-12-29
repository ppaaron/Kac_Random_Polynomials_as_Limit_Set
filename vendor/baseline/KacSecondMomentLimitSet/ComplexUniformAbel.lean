import KacFiniteMomentLimitSet.ComplexLocalAbel

set_option autoImplicit false

open Finset KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem complex_abel_uniform_prefix_bound
    {a : ℕ → ℂ} {n : ℕ} {z : ℂ} {H K δ : ℝ}
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hPrefix : ∀ k ≤ n, ‖∑ j ∈ range (k + 1), a j‖ ≤ H)
    (hPower : ∀ k ≤ n, ‖z‖ ^ k ≤ K) (hNear : ‖1 - z‖ ≤ δ) :
    ‖∑ j ∈ range (n + 1), a j * z ^ j‖ ≤ (1 + δ * n) * H * K := by
  have hSeries : ‖∑ k ∈ range n, (∑ j ∈ range (k + 1), a j) * z ^ k‖ ≤ (n : ℝ) * (H * K) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _k ∈ range n, H * K := by
        apply sum_le_sum
        intro k hk
        have hkn : k ≤ n := (mem_range.mp hk).le
        rw [norm_mul, norm_pow]
        exact mul_le_mul (hPrefix k hkn) (hPower k hkn) (by positivity) hH
      _ = _ := by simp
  have hLast : ‖(∑ j ∈ range (n + 1), a j) * z ^ n‖ ≤ H * K := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul (hPrefix n le_rfl) (hPower n le_rfl) (by positivity) hH
  rw [complex_finite_abel]
  calc
    _ ≤ ‖1 - z‖ * ‖∑ k ∈ range n, (∑ j ∈ range (k + 1), a j) * z ^ k‖ +
        ‖(∑ j ∈ range (n + 1), a j) * z ^ n‖ := by
      exact (norm_add_le _ _).trans_eq (by rw [norm_mul])
    _ ≤ δ * ((n : ℝ) * (H * K)) + H * K := add_le_add
      (mul_le_mul hNear hSeries (norm_nonneg _) hδ) hLast
    _ = _ := by ring

theorem complex_prefix_polynomial_disk_bound
    {a : ℕ → ℂ} {n : ℕ} {m H : ℝ} (hm : 0 < m) (hH : 0 ≤ H) (hn : (n : ℝ) ≤ 2 * m)
    (hPrefix : ∀ k ≤ n, ‖∑ j ∈ range (k + 1), a j‖ ≤ H)
    {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / m) :
    ‖∑ j ∈ range (n + 1), a j * z ^ j‖ ≤ 3 * Real.exp 2 * H := by
  have hNorm : ‖z‖ ≤ 1 + 1 / m := by
    have hh := norm_add_le (z - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at hh
    linarith only [hh, hz]
  have hNormExp : ‖z‖ ≤ Real.exp (1 / m) := by
    have hh := Real.add_one_le_exp (1 / m)
    linarith only [hNorm, hh]
  have hPower (k : ℕ) (hk : k ≤ n) : ‖z‖ ^ k ≤ Real.exp 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg z) hNormExp k).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hkn : (k : ℝ) ≤ 2 * m := (Nat.cast_le.mpr hk).trans hn
    have hh := (div_le_iff₀ hm).mpr hkn
    simpa [div_eq_mul_inv, mul_comm] using hh
  have hNear : ‖1 - z‖ ≤ 1 / m := by simpa only [norm_sub_rev] using hz
  have hBase := complex_abel_uniform_prefix_bound hH (Real.exp_pos 2).le (by positivity) hPrefix hPower hNear
  have hRatio : (1 / m) * (n : ℝ) ≤ 2 := by
    have hh := (div_le_iff₀ hm).mpr hn
    simpa [div_eq_mul_inv, mul_comm] using hh
  refine hBase.trans ?_
  have hh := mul_le_mul_of_nonneg_right (show 1 + (1 / m) * (n : ℝ) ≤ 3 by linarith only [hRatio])
    (mul_nonneg hH (Real.exp_pos 2).le)
  nlinarith only [hh]

end KacSecondMomentLimitSet
