import KacFiniteMomentLimitSet.FilteredHighDerivativeKernel
import KacLimitSet2611.KacLogDerivativeRolle

set_option autoImplicit false

open Finset Complex KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem abs_filtered_log_derivative_normalized_sum
    (ξ : ℕ → ℝ) (E F : Finset ℕ) (n q : ℕ) (t : ℝ) :
    |∑ i ∈ Finset.range (n + 1),
      ((finiteExponentFilter E).eval (i : ℝ) * kacLogDerivativeWeight t q i /
        filteredLogDerivativeScale (finiteExponentFilter E) F t q) * ξ i| =
      |iteratedDeriv q (kacLogCoordinateEval (fun i => (finiteExponentFilter E).eval (i : ℝ) * ξ i) n) t| /
        filteredLogDerivativeScale (finiteExponentFilter E) F t q := by
  have hTerm (i : ℕ) :
      ((finiteExponentFilter E).eval (i : ℝ) * kacLogDerivativeWeight t q i /
        filteredLogDerivativeScale (finiteExponentFilter E) F t q) * ξ i =
      (((finiteExponentFilter E).eval (i : ℝ) * ξ i) * kacLogDerivativeWeight t q i) /
        filteredLogDerivativeScale (finiteExponentFilter E) F t q := by ring
  simp only [hTerm, ← Finset.sum_div, abs_div, iteratedDeriv_kacLogCoordinateEval,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hNonneg : 0 ≤ filteredLogDerivativeScale (finiteExponentFilter E) F t q := Real.sqrt_nonneg _
  rw [abs_of_nonneg hNonneg]

theorem filtered_high_kernel_sum_norm
    (ξ : ℕ → ℝ) (E F : Finset ℕ) (n h q : ℕ) {t : ℝ} (ht : 0 < t)
    (hS : 0 < filteredLogDerivativeScale (finiteExponentFilter E) F t q) (x : ℝ) :
    ‖∑ i ∈ Finset.range (n + 1), (ξ i : ℂ) * filteredHighDerivativeKernel E F t h q i (x : ℂ)‖ =
      shortLogDerivativeFactor t h q (filteredLogDerivativeScale (finiteExponentFilter E) F t q) *
        |iteratedDeriv h (kacLogCoordinateEval (fun i => (finiteExponentFilter E).eval (i : ℝ) * ξ i) n) x| := by
  let C := shortLogDerivativeFactor t h q (filteredLogDerivativeScale (finiteExponentFilter E) F t q)
  have hC : 0 < C := shortLogDerivativeFactor_pos ht hS h q
  have hExp (i : ℕ) : Complex.exp (-(i : ℂ) * (x : ℂ)) = (Real.exp (-x * (i : ℝ)) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hSum : (∑ i ∈ Finset.range (n + 1), (ξ i : ℂ) * filteredHighDerivativeKernel E F t h q i (x : ℂ)) =
      ((C * ∑ i ∈ Finset.range (n + 1), ((finiteExponentFilter E).eval (i : ℝ) * ξ i) * kacLogDerivativeWeight x h i : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [filteredHighDerivativeKernel, hExp]
    dsimp only [C, kacLogDerivativeWeight]
    push_cast
    ring
  rw [hSum, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hC,
    iteratedDeriv_kacLogCoordinateEval]
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, C]

end KacFiniteMomentLimitSet
