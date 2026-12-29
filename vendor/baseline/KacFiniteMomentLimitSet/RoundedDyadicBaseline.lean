import KacFiniteMomentLimitSet.SignedShallowBaseline

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def dyadicShallowBaseline (H A T : ℝ) (u : ℕ) : ℕ :=
  ⌈H + A * Real.log (Real.exp 1 + T / (1 + Real.log 2 * (u : ℝ)))⌉₊

theorem dyadicShallowBaseline_log_nonnegative {T : ℝ} (hT : 0 ≤ T) (u : ℕ) :
    0 ≤ Real.log (Real.exp 1 + T / (1 + Real.log 2 * (u : ℝ))) := by
  have hLog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hDen : 0 ≤ 1 + Real.log 2 * (u : ℝ) := by positivity
  have hRatio := div_nonneg hT hDen
  apply Real.log_nonneg
  linarith only [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1), hRatio]

theorem dyadicShallowBaseline_ge_height {H A T : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T) (u : ℕ) :
    H ≤ (dyadicShallowBaseline H A T u : ℝ) := by
  have hTerm := mul_nonneg hA (dyadicShallowBaseline_log_nonnegative hT u)
  exact (by linarith only [hTerm] : H ≤ H + A * Real.log (Real.exp 1 + T / (1 + Real.log 2 * (u : ℝ)))).trans
    (Nat.le_ceil _)

theorem exists_small_rounded_dyadic_baseline_sum {H A ε : ℝ}
    (hH : 0 ≤ H) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (T : ℝ) (R : ℕ) (S : Finset (Bool × ℕ)),
      0 ≤ T → (R : ℝ) ≤ δ * T → S ⊆ (Finset.univ : Finset Bool) ×ˢ Finset.range R →
      (∑ s ∈ S, (dyadicShallowBaseline H A T s.2 : ℝ)) ≤ ε * T := by
  have hLogPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogOne : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  obtain ⟨δ, hδ, hSmall⟩ := exists_small_signed_shallow_baseline hLogPos hLogOne
    (show 0 ≤ H + 1 by linarith only [hH]) hA hε
  refine ⟨δ, hδ, ?_⟩
  intro T R S hT hR hS
  refine (Finset.sum_le_sum ?_).trans (hSmall T R S hT hR hS)
  intro s _
  have hArg : 0 ≤ H + A * Real.log (Real.exp 1 + T / (1 + Real.log 2 * (s.2 : ℝ))) :=
    add_nonneg hH (mul_nonneg hA (dyadicShallowBaseline_log_nonnegative hT s.2))
  have hCeil := Nat.ceil_lt_add_one hArg
  change (dyadicShallowBaseline H A T s.2 : ℝ) ≤ _
  dsimp only [dyadicShallowBaseline]
  linarith only [hCeil]

end KacFiniteMomentLimitSet
