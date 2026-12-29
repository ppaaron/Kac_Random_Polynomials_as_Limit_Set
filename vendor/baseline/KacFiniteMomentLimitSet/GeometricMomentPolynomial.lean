import KacFiniteMomentLimitSet.GeometricFactorialMoments

set_option autoImplicit false

open Finset Polynomial
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def geometricMomentPolynomial (k : ℕ) : ℝ[X] :=
  C (k.factorial : ℝ) * (1 - X) ^ k -
    ∑ j : Fin k, C ((descPochhammer ℝ k).coeff j.val) * X ^ (k - j.val) * geometricMomentPolynomial j.val
termination_by k
decreasing_by exact j.isLt

theorem geometricMomentPolynomial_at_zero (k : ℕ) : (geometricMomentPolynomial k).eval 0 = (k.factorial : ℝ) := by
  rw [geometricMomentPolynomial]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_one, Polynomial.eval_X, sub_zero, one_pow, mul_one, Polynomial.eval_finset_sum]
  have hZero : (∑ j : Fin k, (descPochhammer ℝ k).coeff j.val * (0 : ℝ) ^ (k - j.val) *
      (geometricMomentPolynomial j.val).eval 0) = 0 := by
    apply sum_eq_zero
    intro j _
    rw [zero_pow (Nat.sub_pos_of_lt j.isLt).ne', mul_zero, zero_mul]
  rw [hZero, sub_zero]

set_option maxHeartbeats 1000000 in
theorem geometricMomentPolynomial_scaled_sum (k : ℕ) {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ < 1) :
    (geometricMomentPolynomial k).eval τ = τ ^ (k + 1) * (∑' n : ℕ, (n : ℝ) ^ k * (1 - τ) ^ n) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let r := 1 - τ
    have hr : 0 ≤ r := by dsimp only [r]; linarith only [hτ₁]
    have hr₁ : r < 1 := by dsimp only [r]; linarith only [hτ]
    have hNorm : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hr] using hr₁
    have hPow (j : ℕ) : Summable (fun n : ℕ => (n : ℝ) ^ j * r ^ n) := summable_pow_mul_geometric_of_norm_lt_one j hNorm
    have hLower (j : Fin k) : Summable (fun n : ℕ => (descPochhammer ℝ k).coeff j.val * ((n : ℝ) ^ j.val * r ^ n)) :=
      (hPow j.val).mul_left _
    have hExpansion : (∑' n : ℕ, (n.descFactorial k : ℝ) * r ^ n) =
        (∑' n : ℕ, (n : ℝ) ^ k * r ^ n) +
        ∑ j : Fin k, (descPochhammer ℝ k).coeff j.val * (∑' n : ℕ, (n : ℝ) ^ j.val * r ^ n) := by
      have hPoint (n : ℕ) : (n.descFactorial k : ℝ) * r ^ n = (n : ℝ) ^ k * r ^ n +
          ∑ j : Fin k, (descPochhammer ℝ k).coeff j.val * ((n : ℝ) ^ j.val * r ^ n) := by
        rw [descFactorial_power_expansion, add_mul, sum_mul]
        congr 1
        apply sum_congr rfl
        intro j _
        ring
      simp_rw [hPoint]
      rw [(hPow k).tsum_add (summable_sum (fun j _ => hLower j)),
        Summable.tsum_finsetSum (fun j _ => hLower j)]
      simp only [tsum_mul_left]
    have hDesc : (∑' n : ℕ, (n.descFactorial k : ℝ) * r ^ n) = (k.factorial : ℝ) * r ^ k / τ ^ (k + 1) := by
      simpa only [r, sub_sub_cancel] using (hasSum_descFactorial_geometric k hr hr₁).tsum_eq
    have hScaledLower : τ ^ (k + 1) * (∑ j : Fin k,
        (descPochhammer ℝ k).coeff j.val * (∑' n : ℕ, (n : ℝ) ^ j.val * r ^ n)) =
        ∑ j : Fin k, (descPochhammer ℝ k).coeff j.val * τ ^ (k - j.val) * (geometricMomentPolynomial j.val).eval τ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      have hPower : τ ^ (k + 1) = τ ^ (k - j.val) * τ ^ (j.val + 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [ih j.val j.isLt]
      dsimp only [r]
      rw [hPower]
      ring
    have hMult := congrArg (fun s : ℝ => τ ^ (k + 1) * s) hExpansion
    dsimp only at hMult
    rw [hDesc, mul_add, hScaledLower] at hMult
    have hCancel : τ ^ (k + 1) * ((k.factorial : ℝ) * r ^ k / τ ^ (k + 1)) = (k.factorial : ℝ) * r ^ k := by
      field_simp [hτ.ne']
    rw [hCancel] at hMult
    rw [geometricMomentPolynomial]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_finset_sum]
    dsimp only [r] at hMult
    linarith only [hMult]

theorem geometricMomentPolynomial_continuous (k : ℕ) : Continuous (fun τ : ℝ => (geometricMomentPolynomial k).eval τ) :=
  (geometricMomentPolynomial k).continuous

end KacFiniteMomentLimitSet
