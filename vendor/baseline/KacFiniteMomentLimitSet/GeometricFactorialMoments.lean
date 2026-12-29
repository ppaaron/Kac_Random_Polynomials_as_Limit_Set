import Mathlib

set_option autoImplicit false

open Finset Polynomial
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 800000 in
theorem hasSum_descFactorial_geometric (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    HasSum (fun n : ℕ => (n.descFactorial k : ℝ) * r ^ n)
      ((k.factorial : ℝ) * r ^ k / (1 - r) ^ (k + 1)) := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one k
    (show ‖r‖ < 1 by simpa only [Real.norm_eq_abs, abs_of_nonneg hr] using hr₁)).mul_left ((k.factorial : ℝ) * r ^ k)
  have hShift : HasSum (fun n : ℕ => ((n + k).descFactorial k : ℝ) * r ^ (n + k))
      ((k.factorial : ℝ) * r ^ k / (1 - r) ^ (k + 1)) := by
    convert h using 1
    · funext n
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      push_cast
      rw [pow_add]
      ring
    · ring
  have hSmall : (∑ n ∈ range k, (n.descFactorial k : ℝ) * r ^ n) = 0 := by
    apply sum_eq_zero
    intro n hn
    rw [Nat.descFactorial_of_lt (mem_range.mp hn), Nat.cast_zero, zero_mul]
  simpa only [hSmall, zero_add] using
    hShift.sum_range_add (f := fun n : ℕ => (n.descFactorial k : ℝ) * r ^ n) (k := k)

theorem descFactorial_power_expansion (k n : ℕ) :
    (n.descFactorial k : ℝ) = (n : ℝ) ^ k +
      ∑ j : Fin k, (descPochhammer ℝ k).coeff j.val * (n : ℝ) ^ j.val := by
  have h := congrArg (fun P : ℝ[X] => P.eval (n : ℝ)) (monic_descPochhammer ℝ k).as_sum
  simp only [descPochhammer_eval_eq_descFactorial, descPochhammer_natDegree, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C] at h
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (descPochhammer ℝ k).coeff j * (n : ℝ) ^ j) k]
  exact h

end KacFiniteMomentLimitSet
