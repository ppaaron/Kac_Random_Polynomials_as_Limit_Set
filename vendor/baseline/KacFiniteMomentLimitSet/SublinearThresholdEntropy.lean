import Mathlib

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem exists_sublinear_threshold_entropy_budget {A ε C D : ℝ}
    (hA : 0 < A) (hC : 1 ≤ C) (hGap : D < A * ε / 2) :
    ∃ δ > 0, ∀ (T U : ℝ) (J : ℕ), 0 ≤ T → (J : ℝ) ≤ δ * T → ε * T ≤ U →
      Real.exp (-(A / 2 * U)) * C ^ J ≤ Real.exp (-(D * T)) := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hLog : 0 ≤ Real.log C := Real.log_nonneg hC
  let g := A * ε / 2 - D
  let δ := g / (Real.log C + 1)
  have hg : 0 < g := sub_pos.mpr hGap
  have hδ : 0 < δ := div_pos hg (by positivity)
  have hDelta : δ * (Real.log C + 1) = g := div_mul_cancel₀ _ (by positivity)
  have hCoef : δ * Real.log C ≤ g := by nlinarith only [hDelta, hδ]
  refine ⟨δ, hδ, ?_⟩
  intro T U J hT hJ hU
  have hEntropy : (J : ℝ) * Real.log C ≤ g * T := by
    have h₁ := mul_le_mul_of_nonneg_right hJ hLog
    have h₂ := mul_le_mul_of_nonneg_right hCoef hT
    nlinarith only [h₁, h₂]
  have hTail := mul_le_mul_of_nonneg_left hU (div_nonneg hA.le (by norm_num : (0 : ℝ) ≤ 2))
  have hPow : C ^ J = Real.exp ((J : ℝ) * Real.log C) := by rw [Real.exp_nat_mul, Real.exp_log hCpos]
  rw [hPow, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  dsimp only [g] at hEntropy
  nlinarith only [hEntropy, hTail]

theorem eventually_sublinear_threshold_entropy_budget
    {ι : Type*} {l : Filter ι} (T : ι → ℝ) (J : ι → ℕ)
    (hT : ∀ᶠ i in l, 0 < T i)
    (hJ : Tendsto (fun i => (J i : ℝ) / T i) l (𝓝 0))
    {A ε C D : ℝ} (hA : 0 < A) (hC : 1 ≤ C) (hGap : D < A * ε / 2) :
    ∀ᶠ i in l, ∀ U : ℝ, ε * T i ≤ U →
      Real.exp (-(A / 2 * U)) * C ^ J i ≤ Real.exp (-(D * T i)) := by
  obtain ⟨δ, hδ, hBudget⟩ := exists_sublinear_threshold_entropy_budget hA hC hGap
  filter_upwards [hT, hJ.eventually (eventually_le_nhds hδ)] with i hTi hJi
  intro U hU
  exact hBudget (T i) U (J i) hTi.le ((div_le_iff₀ hTi).mp hJi) hU

end KacFiniteMomentLimitSet
