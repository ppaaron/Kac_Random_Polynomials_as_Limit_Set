import KacFiniteMomentLimitSet.GaussianWeightedOperations
import KacFiniteMomentLimitSet.FilteredGaussianDerivative

set_option autoImplicit false

open Polynomial MeasureTheory KacLimitSet2611 Finset

namespace KacFiniteMomentLimitSet

theorem gaussianWeightedSeriesL2_finset_sum {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℝ)
    (ha : ∀ i ∈ s, Summable (fun n => |a i n|)) :
    gaussianWeightedSeriesL2 (fun n => ∑ i ∈ s, a i n) = ∑ i ∈ s, gaussianWeightedSeriesL2 (a i) := by
  unfold gaussianWeightedSeriesL2
  simp_rw [sum_smul]
  exact Summable.tsum_finsetSum (fun i hi => gaussianWeightedSeriesL2_summable (ha i hi))

theorem polynomialGaussianSeriesL2_eq_monomial_sum (k : ℕ) (P : ℝ[X]) (hP : P.natDegree ≤ k) (u : ℝ) :
    polynomialGaussianSeriesL2 P u =
      ∑ j ∈ range (k + 1), P.coeff j • polynomialGaussianSeriesL2 (X ^ j) u := by
  have hAbs (j : ℕ) : Summable (fun n : ℕ => |P.coeff j * ((X ^ j : ℝ[X]).eval (n : ℝ) * Real.tanh u ^ n)|) := by
    simpa only [abs_mul] using
      (summable_abs_polynomial_geometric (X ^ j) (Real.abs_tanh_lt_one u)).mul_left |P.coeff j|
  unfold polynomialGaussianSeriesL2
  calc
    gaussianWeightedSeriesL2 (fun n => P.eval (n : ℝ) * Real.tanh u ^ n) =
        gaussianWeightedSeriesL2 (fun n => ∑ j ∈ range (k + 1),
          P.coeff j * ((X ^ j : ℝ[X]).eval (n : ℝ) * Real.tanh u ^ n)) := by
      congr 1
      funext n
      rw [Polynomial.eval_eq_sum_range' (p := P) (n := k + 1) (by omega), sum_mul]
      apply sum_congr rfl
      intro j _
      simp only [eval_pow, eval_X]
      ring
    _ = ∑ j ∈ range (k + 1), gaussianWeightedSeriesL2 (fun n =>
        P.coeff j * ((X ^ j : ℝ[X]).eval (n : ℝ) * Real.tanh u ^ n)) :=
      gaussianWeightedSeriesL2_finset_sum _ _ (fun j _ => hAbs j)
    _ = _ := by simp only [gaussianWeightedSeriesL2_const_mul]

end KacFiniteMomentLimitSet
