import KacSecondMomentLimitSet.RealBlockTaylor

set_option autoImplicit false

open Polynomial Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

def signedCoefficientDifference (β : ℝ) (a b : ℕ → ℝ) (j : ℕ) : ℝ := β ^ j * (a j - b j)

theorem signedCoefficientDifference_kacEval (β x : ℝ) (a b : ℕ → ℝ) (N : ℕ) :
    kacEval (signedCoefficientDifference β a b) N x = kacEval a N (β * x) - kacEval b N (β * x) := by
  simp only [kacEval, signedCoefficientDifference, mul_pow, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  ring

theorem signedCoefficientDifference_eval₂ (β : ℝ) (a b : ℕ → ℝ) (N : ℕ) (y : ℂ) :
    (kacPolynomial (signedCoefficientDifference β a b) N).eval₂ Complex.ofRealHom y =
      (kacPolynomial a N).eval₂ Complex.ofRealHom ((β : ℂ) * y) -
        (kacPolynomial b N).eval₂ Complex.ofRealHom ((β : ℂ) * y) := by
  simp only [kacPolynomial, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, signedCoefficientDifference, map_mul, map_pow, map_sub,
    Complex.ofRealHom_eq_coe, mul_pow, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_C, Complex.ofRealHom_eq_coe]
  ring

end KacSecondMomentLimitSet
