import KacSecondMomentLimitSet.GeometricBlockPartition

set_option autoImplicit false

open Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

def geometricBlockLabels (K : ℕ) : Finset (Bool × ℕ) := (range K).map geometricBlockLabelEmbedding

theorem geometricBlockLabels_card (K : ℕ) : (geometricBlockLabels K).card = K := by
  simp only [geometricBlockLabels, card_map, card_range]

theorem mem_geometricBlockLabels_iff (K : ℕ) (s : Bool × ℕ) :
    s ∈ geometricBlockLabels K ↔ ∃ k < K, geometricBlockLabel k = s := by
  simp only [geometricBlockLabels, mem_map, mem_range, geometricBlockLabelEmbedding, Function.Embedding.coeFn_mk]

theorem sum_geometricBlockLabels {M : Type*} [AddCommMonoid M] (K : ℕ) (f : ℕ → M) :
    (∑ s ∈ geometricBlockLabels K, f (geometricBlockLabelIndex s)) = ∑ k ∈ range K, f k := by
  simp only [geometricBlockLabels, Finset.sum_map, geometricBlockLabelEmbedding, Function.Embedding.coeFn_mk,
    geometricBlockLabel_left_inverse]

theorem geometricBlockLength_lower (m₀ k : ℕ) : m₀ ≤ geometricBlockLength m₀ k := by
  cases k with
  | zero => rfl
  | succ k =>
    have hPow : (1 : ℕ) ≤ 2 ^ k := Nat.succ_le_of_lt (pow_pos (by norm_num) k)
    simpa only [geometricBlockLength, mul_one] using Nat.mul_le_mul_left m₀ hPow

theorem geometricBlock_log_center {m₀ : ℕ} (hm₀ : 0 < m₀) (k : ℕ) :
    (1 / 2 : ℝ) * Real.log (geometricBlockLength m₀ k : ℝ) =
      (1 / 2) * Real.log (m₀ : ℝ) + ((1 / 2) * Real.log 2) * ((geometricBlockLabel k).2 : ℝ) := by
  have hPos : (0 : ℝ) < m₀ := by exact_mod_cast hm₀
  cases k with
  | zero => simp only [geometricBlockLength, geometricBlockLabel, Nat.cast_zero, mul_zero, add_zero]
  | succ k =>
    simp only [geometricBlockLength, geometricBlockLabel, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_mul hPos.ne' (pow_pos (by norm_num : (0 : ℝ) < 2) k).ne', Real.log_pow]
    ring

theorem geometricBlock_degree_bound (m₀ k : ℕ) :
    ((growingBlockStart (geometricBlockLength m₀) k + (geometricBlockLength m₀ k - 1) : ℕ) : ℝ) ≤
      2 * (geometricBlockLength m₀ k : ℝ) := by
  have hNat : growingBlockStart (geometricBlockLength m₀) k + (geometricBlockLength m₀ k - 1) ≤
      2 * geometricBlockLength m₀ k := by
    cases k with
    | zero => simp only [growingBlockStart_zero, zero_add]; omega
    | succ k => rw [geometricBlockStart_eq_length]; omega
  exact_mod_cast hNat

theorem geometricBlock_support {m₀ : ℕ} (k : ℕ) {a ρ : ℝ}
    (hPrefix : (1 / 2 : ℝ) * Real.log (m₀ : ℝ) + 1 ≤ a - ρ) :
    (geometricBlockLength m₀ k : ℝ) ≤ (growingBlockStart (geometricBlockLength m₀) k : ℝ) ∨
      (1 / 2 : ℝ) * Real.log (geometricBlockLength m₀ k : ℝ) + 1 ≤ a - ρ := by
  cases k with
  | zero => exact Or.inr hPrefix
  | succ k => exact Or.inl (by rw [geometricBlockStart_eq_length])

end KacSecondMomentLimitSet
