import KacSecondMomentLimitSet.GrowingBlockModel
import KacSecondMomentLimitSet.MaskedBlockPolynomials

set_option autoImplicit false

open Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem masked_growing_block_absolute_signed_prefix_le
    {d : ℕ → ℕ} (hd : ∀ k, 0 < d k) (β : Bool → ℝ) (hβ : ∀ σ, |β σ| = 1)
    (z : ℕ → ((ℕ → ℝ) × (ℕ → ℝ))) (k N : ℕ) (σ : Bool) {r : ℕ} (hr : r ≤ d k) :
    |∑ i ∈ range r, rowMask (fun j => (β σ) ^ j *
      (originalGrowingPath hd z j - gaussianGrowingPath hd z j)) N (growingBlockStart d k + i)| ≤
      prefixBlockAmplitude β (d k) (z k) * Real.sqrt (d k : ℝ) := by
  apply masked_block_prefix_bound (fun j => (β σ) ^ j *
    (originalGrowingPath hd z j - gaussianGrowingPath hd z j)) N (growingBlockStart d k) (d k)
    (fun t ht => growing_block_absolute_signed_prefix_le hd β hβ z k σ ht) r hr

theorem prefixBlockAmplitude_le_exp_log (β : Bool → ℝ) (n : ℕ)
    (z : (ℕ → ℝ) × (ℕ → ℝ)) :
    prefixBlockAmplitude β n z ≤ Real.exp (logPrefixBlockAmplitude β n z) := by
  rw [logPrefixBlockAmplitude, Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
  exact le_max_right _ _

end KacSecondMomentLimitSet
