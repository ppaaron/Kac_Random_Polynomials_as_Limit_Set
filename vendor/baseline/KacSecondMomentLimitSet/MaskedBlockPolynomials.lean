import KacSecondMomentLimitSet.GeometricBlockPartition
import KacSecondMomentLimitSet.RealBlockTaylor

set_option autoImplicit false

open Polynomial Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

def rowMask (a : ℕ → ℝ) (N j : ℕ) : ℝ := if j ≤ N then a j else 0

theorem sum_range_row_mask {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N l r : ℕ) :
    (∑ i ∈ range r, if l + i ≤ N then f i else 0) = ∑ i ∈ range (min r (N + 1 - l)), f i := by
  have hFilter : (range r).filter (fun i => l + i ≤ N) = range (min r (N + 1 - l)) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [← Finset.sum_filter, hFilter]

theorem masked_block_prefix_bound (a : ℕ → ℝ) (N l d : ℕ) {H : ℝ}
    (hPrefix : ∀ r ≤ d, |∑ i ∈ range r, a (l + i)| ≤ H) :
    ∀ r ≤ d, |∑ i ∈ range r, rowMask a N (l + i)| ≤ H := by
  intro r hr
  simp only [rowMask]
  rw [sum_range_row_mask]
  exact hPrefix _ ((min_le_left _ _).trans hr)

theorem realShiftedBlockPolynomial_eq_monomial_sum (a : ℕ → ℝ) (l d : ℕ) (hd : 0 < d) :
    realShiftedBlockPolynomial a l (d - 1) = ∑ i ∈ range d, Polynomial.monomial (l + i) (a i) := by
  rw [realShiftedBlockPolynomial, kacPolynomial, Nat.sub_add_cancel (Nat.succ_le_of_lt hd), Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_add]
  ring

theorem kacPolynomial_eq_masked_growing_blocks (a : ℕ → ℝ) (N K : ℕ)
    (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) (hEnd : N + 1 ≤ growingBlockStart d K) :
    kacPolynomial a N = ∑ k ∈ range K, realShiftedBlockPolynomial
      (fun i => rowMask a N (growingBlockStart d k + i)) (growingBlockStart d k) (d k - 1) := by
  have hBlocks := sum_growing_blocks d (fun j => Polynomial.monomial j (rowMask a N j)) K
  have hBlockEq (k : ℕ) : realShiftedBlockPolynomial
      (fun i => rowMask a N (growingBlockStart d k + i)) (growingBlockStart d k) (d k - 1) =
      ∑ i ∈ range (d k), Polynomial.monomial (growingBlockStart d k + i)
        (rowMask a N (growingBlockStart d k + i)) :=
    realShiftedBlockPolynomial_eq_monomial_sum _ _ _ (hd k)
  rw [kacPolynomial]
  simp_rw [hBlockEq]
  rw [hBlocks]
  have hMask (j : ℕ) : Polynomial.monomial j (rowMask a N j) =
      if j ≤ N then Polynomial.monomial j (a j) else 0 := by
    dsimp only [rowMask]
    split_ifs <;> simp
  simp_rw [hMask]
  rw [← Finset.sum_filter]
  have hFilter : (range (growingBlockStart d K)).filter (fun j => j ≤ N) = range (N + 1) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [hFilter]
  apply sum_congr rfl
  intro j _
  exact Polynomial.C_mul_X_pow_eq_monomial

theorem geometric_blocks_cover_degree {m₀ : ℕ} (hm₀ : 0 < m₀) (N : ℕ) :
    N + 1 ≤ growingBlockStart (geometricBlockLength m₀) (Nat.log 2 (N + 1) + 2) := by
  have hPow := Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) (N + 1)
  rw [show Nat.log 2 (N + 1) + 2 = (Nat.log 2 (N + 1) + 1) + 1 by omega, geometricBlockStart_succ]
  have hMul : 2 ^ (Nat.log 2 (N + 1) + 1) ≤ m₀ * 2 ^ (Nat.log 2 (N + 1) + 1) := by
    exact Nat.le_mul_of_pos_left _ hm₀
  exact hPow.le.trans hMul

end KacSecondMomentLimitSet
