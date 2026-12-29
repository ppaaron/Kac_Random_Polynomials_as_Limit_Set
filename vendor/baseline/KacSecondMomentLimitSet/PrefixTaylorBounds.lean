import KacSecondMomentLimitSet.ComplexUniformAbel
import KacSecondMomentLimitSet.PolynomialCauchyCoefficients
import KacSecondMomentLimitSet.PolynomialGeometricRemainder

set_option autoImplicit false

open Polynomial Metric Set Finset
open scoped BigOperators

namespace KacSecondMomentLimitSet

noncomputable def prefixPolynomial (a : ℕ → ℂ) (n : ℕ) : ℂ[X] :=
  ∑ j ∈ range (n + 1), Polynomial.monomial j (a j)

theorem prefixPolynomial_eval (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    (prefixPolynomial a n).eval z = ∑ j ∈ range (n + 1), a j * z ^ j := by
  simp only [prefixPolynomial, eval_finset_sum, eval_monomial]

theorem prefix_polynomial_taylor_coefficient_bound
    {a : ℕ → ℂ} {n : ℕ} {m H : ℝ} (hm : 0 < m) (hH : 0 ≤ H) (hn : (n : ℝ) ≤ 2 * m)
    (hPrefix : ∀ k ≤ n, ‖∑ j ∈ range (k + 1), a j‖ ≤ H) (r : ℕ) :
    ‖((prefixPolynomial a n).taylor 1).coeff r‖ ≤ (3 * Real.exp 2 * H) * m ^ r := by
  have hSphere (z : ℂ) (hz : z ∈ sphere (1 : ℂ) (1 / m)) :
      ‖(prefixPolynomial a n).eval z‖ ≤ 3 * Real.exp 2 * H := by
    rw [prefixPolynomial_eval]
    exact complex_prefix_polynomial_disk_bound hm hH hn hPrefix (mem_sphere_iff_norm.mp hz).le
  have hBound := polynomial_taylor_coefficient_cauchy_bound (prefixPolynomial a n) (by positivity) hSphere r
  refine hBound.trans_eq ?_
  rw [one_div_pow, div_div_eq_mul_div, div_one]

theorem prefix_polynomial_taylor_remainder_bound
    {a : ℕ → ℂ} {n : ℕ} {m H : ℝ} (hm : 0 < m) (hH : 0 ≤ H) (hn : (n : ℝ) ≤ 2 * m)
    (hPrefix : ∀ k ≤ n, ‖∑ j ∈ range (k + 1), a j‖ ≤ H) (q : ℕ) (y : ℂ)
    (hy : m * ‖y - 1‖ ≤ 1 / 2) :
    ‖(prefixPolynomial a n).eval y - (polynomialTaylorTruncation (prefixPolynomial a n) 1 q).eval y‖ ≤
      (6 * Real.exp 2 * H) * (m * ‖y - 1‖) ^ (q + 1) := by
  have hTail := polynomial_geometric_remainder_bound ((prefixPolynomial a n).taylor 1)
    (show 0 ≤ 3 * Real.exp 2 * H by positivity) hm.le
    (prefix_polynomial_taylor_coefficient_bound hm hH hn hPrefix) q (y - 1) hy
  rw [Polynomial.taylor_eval_sub, ← polynomialTaylorTruncation_eval] at hTail
  exact hTail.trans_eq (by ring)

end KacSecondMomentLimitSet
