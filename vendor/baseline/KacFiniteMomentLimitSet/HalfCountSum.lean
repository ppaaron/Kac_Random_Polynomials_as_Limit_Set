import Mathlib

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem sum_nat_count_le_twice_halves_add_card
    {ι : Type*} (S : Finset ι) (N : ι → ℕ) :
    (∑ i ∈ S, (N i : ℝ)) ≤ 2 * (∑ i ∈ S, ((N i / 2 : ℕ) : ℝ)) + (S.card : ℝ) := by
  calc
    _ ≤ ∑ i ∈ S, (2 * ((N i / 2 : ℕ) : ℝ) + 1) := by
      apply Finset.sum_le_sum
      intro i _
      have hi : N i ≤ 2 * (N i / 2) + 1 := by omega
      exact_mod_cast hi
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp

theorem count_sum_forces_half_count_excess
    {ι : Type*} (S : Finset ι) (N b : ι → ℕ) {C : ℕ} {ρ T : ℝ}
    (hC : (C : ℝ) ≤ ρ * T / 4)
    (hb : (∑ i ∈ S, (b i : ℝ)) ≤ ρ * T / 8)
    (hCard : (S.card : ℝ) ≤ ρ * T / 4)
    (hCount : ρ * T ≤ ∑ i ∈ S, (N i : ℝ)) :
    C + (∑ i ∈ S, b i) ≤ ∑ i ∈ S, N i / 2 := by
  have hHalf := sum_nat_count_le_twice_halves_add_card S N
  have hCast : (C : ℝ) + (∑ i ∈ S, (b i : ℝ)) ≤ ∑ i ∈ S, ((N i / 2 : ℕ) : ℝ) := by
    linarith only [hHalf, hC, hb, hCard, hCount]
  exact_mod_cast hCast

theorem ceil_linear_cap_bounds {ρ T : ℝ} (hρT : 16 ≤ ρ * T) :
    ρ * T / 8 ≤ (⌈ρ * T / 8⌉₊ : ℝ) ∧
    (⌈ρ * T / 8⌉₊ : ℝ) ≤ ρ * T / 4 ∧
    ρ * T / 32 ≤ ((⌈ρ * T / 8⌉₊ / 2 : ℕ) : ℝ) := by
  have hNonneg : 0 ≤ ρ * T / 8 := by linarith only [hρT]
  have hLow := Nat.le_ceil (ρ * T / 8)
  have hHigh := Nat.ceil_lt_add_one hNonneg
  have hNat : ⌈ρ * T / 8⌉₊ ≤ 2 * (⌈ρ * T / 8⌉₊ / 2) + 1 := by omega
  have hCast : (⌈ρ * T / 8⌉₊ : ℝ) ≤ 2 * ((⌈ρ * T / 8⌉₊ / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hNat
  exact ⟨hLow, by linarith only [hHigh, hρT], by linarith only [hLow, hCast, hρT]⟩

theorem signed_rows_card_le_twice_range
    {R : ℕ} {S : Finset (Bool × ℕ)}
    (hS : S ⊆ (Finset.univ : Finset Bool) ×ˢ Finset.range R) :
    (S.card : ℝ) ≤ 2 * (R : ℝ) := by
  have hCard := Finset.card_le_card hS
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool, Finset.card_range] at hCard
  exact_mod_cast hCard

end KacFiniteMomentLimitSet
