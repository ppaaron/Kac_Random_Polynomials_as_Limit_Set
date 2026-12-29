import KacFiniteMomentLimitSet.LinearShallowBaseline

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem exists_small_signed_shallow_log_sum {α ε : ℝ}
    (hα : 0 < α) (hαOne : α ≤ 1) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (T : ℝ) (R : ℕ) (S : Finset (Bool × ℕ)),
      0 ≤ T → (R : ℝ) ≤ δ * T → S ⊆ (Finset.univ : Finset Bool) ×ˢ Finset.range R →
      (∑ s ∈ S, Real.log (Real.exp 1 + T / (1 + α * (s.2 : ℝ)))) ≤ ε * T := by
  obtain ⟨δ, hδ, hSmall⟩ := exists_small_linear_shallow_baseline_sum hα hαOne
    (show 0 < ε / 2 by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro T R S hT hR hS
  have hTerm (s : Bool × ℕ) : 0 ≤ Real.log (Real.exp 1 + T / (1 + α * (s.2 : ℝ))) := by
    apply Real.log_nonneg
    have hExp : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have hRatio : 0 ≤ T / (1 + α * (s.2 : ℝ)) := div_nonneg hT (by positivity)
    linarith only [hExp, hRatio]
  calc
    _ ≤ ∑ s ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range R,
        Real.log (Real.exp 1 + T / (1 + α * (s.2 : ℝ))) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS (fun s _ _ => hTerm s)
    _ = 2 * ∑ j ∈ Finset.range R, Real.log (Real.exp 1 + T / (1 + α * (j : ℝ))) := by
      rw [Finset.sum_product]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
    _ ≤ 2 * (ε / 2 * T) := mul_le_mul_of_nonneg_left (hSmall T R hT hR) (by norm_num)
    _ = _ := by ring

theorem exists_small_signed_shallow_baseline {α H A ε : ℝ}
    (hα : 0 < α) (hαOne : α ≤ 1) (hH : 0 ≤ H) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (T : ℝ) (R : ℕ) (S : Finset (Bool × ℕ)),
      0 ≤ T → (R : ℝ) ≤ δ * T → S ⊆ (Finset.univ : Finset Bool) ×ˢ Finset.range R →
      (∑ s ∈ S, (H + A * Real.log (Real.exp 1 + T / (1 + α * (s.2 : ℝ))))) ≤ ε * T := by
  obtain ⟨δ₁, hδ₁, hLogs⟩ := exists_small_signed_shallow_log_sum hα hαOne
    (show 0 < ε / (2 * (A + 1)) by positivity)
  let δ := min δ₁ (ε / (4 * (H + 1)))
  have hδ : 0 < δ := lt_min hδ₁ (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro T R S hT hR hS
  have hR₁ : (R : ℝ) ≤ δ₁ * T := hR.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hT)
  have hR₂ : (R : ℝ) ≤ (ε / (4 * (H + 1))) * T := hR.trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hT)
  have hCard : (S.card : ℝ) ≤ 2 * (R : ℝ) := by
    have h := Finset.card_le_card hS
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, Finset.card_range] at h
    exact_mod_cast h
  have hBase : H * (S.card : ℝ) ≤ ε / 2 * T := by
    have h₁ := mul_le_mul_of_nonneg_left hCard hH
    have h₂ := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (H + 1))).mp
      (by simpa only [div_mul_eq_mul_div] using hR₂ : (R : ℝ) ≤ ε * T / (4 * (H + 1)))
    nlinarith only [h₁, h₂, Nat.cast_nonneg (α := ℝ) R, mul_nonneg hε.le hT]
  have hLog := mul_le_mul_of_nonneg_left (hLogs T R S hT hR₁ hS) hA
  have hCoeff : A * (ε / (2 * (A + 1))) ≤ ε / 2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (A + 1))).mpr
    nlinarith only [hε]
  have hBound := mul_le_mul_of_nonneg_right hCoeff hT
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, nsmul_eq_mul]
  nlinarith only [hBase, hLog, hBound]

end KacFiniteMomentLimitSet
