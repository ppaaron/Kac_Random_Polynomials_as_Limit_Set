import KacLimitSet2611.GrowingBlockPartition

set_option autoImplicit false

open Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

def geometricBlockLength (m₀ : ℕ) : ℕ → ℕ
  | 0 => m₀
  | k + 1 => m₀ * 2 ^ k

theorem geometricBlockLength_pos {m₀ : ℕ} (hm₀ : 0 < m₀) (k : ℕ) : 0 < geometricBlockLength m₀ k := by
  cases k with
  | zero => exact hm₀
  | succ k => exact Nat.mul_pos hm₀ (pow_pos (by norm_num) k)

theorem geometricBlockStart_succ (m₀ k : ℕ) :
    growingBlockStart (geometricBlockLength m₀) (k + 1) = m₀ * 2 ^ k := by
  induction k with
  | zero => simp only [growingBlockStart_succ, growingBlockStart_zero, geometricBlockLength, zero_add, pow_zero, mul_one]
  | succ k ih =>
    rw [growingBlockStart_succ, ih, geometricBlockLength, pow_succ]
    ring

theorem geometricBlockStart_eq_length (m₀ k : ℕ) :
    growingBlockStart (geometricBlockLength m₀) (k + 1) = geometricBlockLength m₀ (k + 1) :=
  geometricBlockStart_succ m₀ k

theorem sum_growing_blocks {M : Type*} [AddCommMonoid M] (d : ℕ → ℕ) (f : ℕ → M) (K : ℕ) :
    (∑ k ∈ range K, ∑ i ∈ range (d k), f (growingBlockStart d k + i)) =
      ∑ j ∈ range (growingBlockStart d K), f j := by
  induction K with
  | zero => simp only [sum_range_zero, growingBlockStart_zero]
  | succ K ih =>
    rw [sum_range_succ, ih, growingBlockStart_succ, Finset.sum_range_add]

def geometricBlockLabel : ℕ → Bool × ℕ
  | 0 => (false, 0)
  | k + 1 => (true, k)

def geometricBlockLabelIndex (s : Bool × ℕ) : ℕ := if s.1 = true then s.2 + 1 else 0

theorem geometricBlockLabel_left_inverse (k : ℕ) :
    geometricBlockLabelIndex (geometricBlockLabel k) = k := by
  cases k <;> rfl

theorem geometricBlockLabel_injective : Function.Injective geometricBlockLabel :=
  Function.LeftInverse.injective geometricBlockLabel_left_inverse

def geometricBlockLabelEmbedding : ℕ ↪ Bool × ℕ :=
  ⟨geometricBlockLabel, geometricBlockLabel_injective⟩

end KacSecondMomentLimitSet
