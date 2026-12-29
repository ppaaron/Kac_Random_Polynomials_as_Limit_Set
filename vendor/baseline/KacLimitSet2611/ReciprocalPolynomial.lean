import KacLimitSet2611.PairedAbel

/-! The deterministic no-exterior-zero consequence of the paired Abel criterion.
All coefficient blocks are allowed, including blocks whose leading coefficient is zero. -/

open Finset
open scoped BigOperators

namespace KacLimitSet2611

def kacEval (ξ : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), ξ j * x ^ j

def reciprocalEval (ξ : ℕ → ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), ξ (n - j) * y ^ j

noncomputable def kacPolynomial (ξ : ℕ → ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ j ∈ range (n + 1), Polynomial.C (ξ j) * Polynomial.X ^ j

theorem kacPolynomial_eval (ξ : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    (kacPolynomial ξ n).eval x = kacEval ξ n x := by
  simp [kacPolynomial, kacEval, Polynomial.eval_finset_sum]

theorem sum_range_pairs (f : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ range (2 * n), f j) = ∑ k ∈ range n, (f (2 * k) + f (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
      rw [sum_range_succ, sum_range_succ, ih, sum_range_succ]
      ring

/-- Reciprocal evaluation uses the nominal index n, not the actual polynomial degree. -/
theorem reciprocalEval_eq (ξ : ℕ → ℝ) (n : ℕ) {y : ℝ} (hy : y ≠ 0) :
    reciprocalEval ξ n y = y ^ n * kacEval ξ n y⁻¹ := by
  have hreflect := sum_range_reflect (fun j => ξ j * y ^ (n - j)) (n + 1)
  have hleft : (∑ j ∈ range (n + 1), ξ (n + 1 - 1 - j) * y ^ (n - (n + 1 - 1 - j))) =
      reciprocalEval ξ n y := by
    unfold reciprocalEval
    apply sum_congr rfl
    intro j hj
    have hjn : j ≤ n := by have := mem_range.mp hj; omega
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self hjn]
  rw [hleft] at hreflect
  rw [hreflect, kacEval, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [pow_sub₀ y hy (by have := mem_range.mp hj; omega), inv_pow]
  ring

/-- Reversed odd/even pairs give exactly sigma times the reciprocal polynomial. -/
theorem scaled_reciprocal_eq_paired (ξ : ℕ → ℝ) (m : ℕ) (σ y : ℝ) :
    σ * reciprocalEval ξ (2 * m + 1) y =
      pairedEval (fun j => σ * ξ (2 * (m - j) + 1))
        (fun j => σ * ξ (2 * (m - j))) m y := by
  unfold reciprocalEval pairedEval
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, sum_range_pairs, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hjm : j ≤ m := by have := mem_range.mp hj; omega
  rw [show 2 * m + 1 - 2 * j = 2 * (m - j) + 1 by omega,
    show 2 * m + 1 - (2 * j + 1) = 2 * (m - j) by omega, pow_succ]
  ring

theorem exists_reversed_pair_ne_zero {ξ : ℕ → ℝ} {m : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (hne : ∃ j ≤ 2 * m + 1, ξ j ≠ 0) :
    ∃ k ≤ m, σ * ξ (2 * (m - k) + 1) ≠ 0 ∨ σ * ξ (2 * (m - k)) ≠ 0 := by
  obtain ⟨j, hj, hξ⟩ := hne
  refine ⟨m - j / 2, Nat.sub_le _ _, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
  · right
    rw [show 2 * (m - (m - j / 2)) = j by omega]
    exact mul_ne_zero hσ hξ
  · left
    rw [show 2 * (m - (m - j / 2)) + 1 = j by omega]
    exact mul_ne_zero hσ hξ

/-- The finite partial-sum cone excludes every real root outside the unit interval.
The scalar sigma may be any nonzero real number, in particular either sign. -/
theorem kacEval_ne_zero_of_paired_cone {ξ : ℕ → ℝ} {m : ℕ} {σ : ℝ}
    (hσ : σ ≠ 0) (hne : ∃ j ≤ 2 * m + 1, ξ j ≠ 0)
    (hcone : ∀ k ≤ m,
      prefixSum (fun j => σ * ξ (2 * (m - j) + 1)) k ≤
        -|prefixSum (fun j => σ * ξ (2 * (m - j))) k|)
    {x : ℝ} (hx : 1 < |x|) : kacEval ξ (2 * m + 1) x ≠ 0 := by
  have hx0 : x ≠ 0 := by intro h; norm_num [h] at hx
  have hy : |x⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hx
  have hneg := pairedEval_neg hcone (exists_reversed_pair_ne_zero hσ hne)
    (inv_ne_zero hx0) hy
  rw [← scaled_reciprocal_eq_paired, reciprocalEval_eq ξ _ (inv_ne_zero hx0), inv_inv] at hneg
  intro hzero
  rw [hzero, mul_zero, mul_zero] at hneg
  exact (lt_irrefl 0) hneg

theorem kacPolynomial_not_isRoot_of_paired_cone {ξ : ℕ → ℝ} {m : ℕ} {σ : ℝ}
    (hσ : σ ≠ 0) (hne : ∃ j ≤ 2 * m + 1, ξ j ≠ 0)
    (hcone : ∀ k ≤ m,
      prefixSum (fun j => σ * ξ (2 * (m - j) + 1)) k ≤
        -|prefixSum (fun j => σ * ξ (2 * (m - j))) k|)
    {x : ℝ} (hx : 1 < |x|) : ¬ (kacPolynomial ξ (2 * m + 1)).IsRoot x := by
  simpa only [Polynomial.IsRoot, kacPolynomial_eval] using
    kacEval_ne_zero_of_paired_cone hσ hne hcone hx

end KacLimitSet2611
