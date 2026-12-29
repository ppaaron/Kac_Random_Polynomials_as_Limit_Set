import Mathlib

set_option autoImplicit false

namespace KacFiniteMomentLimitSet

theorem sampling_exponential_sqrt_lower {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ b : ℝ, 0 < b → b ≤ 1 →
      Real.exp (-B / b) ≤ Real.sqrt ((c / b) * Real.exp (-A / b)) := by
  let B : ℝ := A + |Real.log c| + 1
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro b hb hb₁
  have hAbs : |Real.log c| ≤ (2 * B - A) / b := by
    apply (le_div_iff₀ hb).mpr
    have hMul : |Real.log c| * b ≤ |Real.log c| :=
      mul_le_of_le_one_right (abs_nonneg _) hb₁
    dsimp only [B]
    linarith only [hMul, hA, abs_nonneg (Real.log c)]
  have hExponent : -2 * B / b ≤ Real.log c - A / b := by
    have hLog := (neg_le_neg hAbs).trans (neg_abs_le (Real.log c))
    calc
      _ = -((2 * B - A) / b) - A / b := by ring
      _ ≤ _ := sub_le_sub_right hLog _
  have hSq : Real.exp (-B / b) ^ 2 ≤ (c / b) * Real.exp (-A / b) := by
    calc
      _ = Real.exp (-2 * B / b) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ Real.exp (Real.log c - A / b) := Real.exp_le_exp.mpr hExponent
      _ = c * Real.exp (-A / b) := by rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hc, neg_div]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((le_div_iff₀ hb).mpr (mul_le_of_le_one_right hc.le hb₁)) (Real.exp_pos _).le
  exact Real.le_sqrt_of_sq_le hSq

theorem inverse_sqrt_sampling_power_exp_bound {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ N : ℕ,
      (Real.sqrt ((c / b) * Real.exp (-A / b)) ^ N)⁻¹ ≤ Real.exp (B * (N : ℝ) / b) := by
  obtain ⟨B, hB, hLower⟩ := sampling_exponential_sqrt_lower hc hA
  refine ⟨B, hB, ?_⟩
  intro b hb hb₁ N
  calc
    _ ≤ (Real.exp (-B / b) ^ N)⁻¹ :=
      inv_anti₀ (pow_pos (Real.exp_pos _) N)
        (pow_le_pow_left₀ (Real.exp_pos _).le (hLower b hb hb₁) N)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring

end KacFiniteMomentLimitSet
