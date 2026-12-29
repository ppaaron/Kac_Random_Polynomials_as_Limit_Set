import KacFiniteMomentLimitSet.MaskedPhaseLinearJet

set_option autoImplicit false

namespace KacFiniteMomentLimitSet

theorem maskedPhaseLinearWeight_abs_le {d : ℕ} (b : Fin d → ℕ → ℝ)
    (α : ℕ → ℝ) (hα : ∀ i, |α i| = 1) (J : Finset ℕ) (j : Fin d) (i : ℕ) :
    |maskedPhaseLinearWeight b α J j i| ≤ |b j i| := by
  classical
  by_cases hi : i ∈ J
  · simp only [maskedPhaseLinearWeight, if_pos hi, abs_zero]
    exact abs_nonneg _
  · simp only [maskedPhaseLinearWeight, if_neg hi, abs_mul, hα, mul_one, le_refl]

end KacFiniteMomentLimitSet
