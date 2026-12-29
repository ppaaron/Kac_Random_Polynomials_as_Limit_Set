import KacSecondMomentLimitSet.NormalizedBlockTaylor
import KacLimitSet2611.ReciprocalPolynomial

set_option autoImplicit false

open Polynomial Finset Set KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

noncomputable def realShiftedBlockPolynomial (a : ℕ → ℝ) (l n : ℕ) : ℝ[X] :=
  Polynomial.X ^ l * kacPolynomial a n

theorem realShiftedBlockPolynomial_map (a : ℕ → ℝ) (l n : ℕ) :
    (realShiftedBlockPolynomial a l n).map Complex.ofRealHom =
      shiftedBlockPolynomial (fun j => (a j : ℂ)) l n := by
  simp only [realShiftedBlockPolynomial, shiftedBlockPolynomial, prefixPolynomial, kacPolynomial,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum, Polynomial.map_C,
    Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_monomial, Complex.ofRealHom_eq_coe]

theorem complex_prefix_bound_of_real {a : ℕ → ℝ} {n : ℕ} {H : ℝ}
    (hPrefix : ∀ k ≤ n, |∑ j ∈ range (k + 1), a j| ≤ H) :
    ∀ k ≤ n, ‖∑ j ∈ range (k + 1), (a j : ℂ)‖ ≤ H := by
  intro k hk
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  exact hPrefix k hk

theorem real_block_deep_taylor_bound {a : ℕ → ℝ} {l n : ℕ} {m A : ℝ}
    (hm : 0 < m) (hA : 0 ≤ A) (hDegree : ((l + n : ℕ) : ℝ) ≤ 2 * m)
    (hPrefix : ∀ k ≤ n, |∑ j ∈ range (k + 1), a j| ≤ A * Real.sqrt m) (q : ℕ) :
    ∃ S : ℝ[X], S.natDegree ≤ q ∧ ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 / 4 →
      1 ≤ z.re - (1 / 2) * Real.log m →
      ‖(Complex.cosh z)⁻¹ * ((realShiftedBlockPolynomial a l n).eval₂ Complex.ofRealHom (Complex.tanh z) -
        S.eval₂ Complex.ofRealHom (Complex.tanh z))‖ ≤
        blockTaylorConstant q * A * Real.exp (-(2 * (q : ℝ) + 3) * (z.re - (1 / 2) * Real.log m)) := by
  let P := realShiftedBlockPolynomial a l n
  let S := polynomialTaylorTruncation P 1 q
  have hMap : P.map Complex.ofRealHom = shiftedBlockPolynomial (fun j => (a j : ℂ)) l n :=
    realShiftedBlockPolynomial_map a l n
  have hSMap : S.map Complex.ofRealHom =
      polynomialTaylorTruncation (shiftedBlockPolynomial (fun j => (a j : ℂ)) l n) 1 q := by
    rw [show S = polynomialTaylorTruncation P 1 q from rfl, polynomialTaylorTruncation_map, hMap]
    rfl
  refine ⟨S, polynomialTaylorTruncation_natDegree P 1 q, ?_⟩
  intro z hx hy hDeep
  rw [Polynomial.eval₂_eq_eval_map, Polynomial.eval₂_eq_eval_map, hMap, hSMap]
  exact block_deep_taylor_exponential_bound hm hA hDegree (complex_prefix_bound_of_real hPrefix) q hx hy
    (block_deep_geometry_small hm hDeep)

theorem real_block_shallow_abel_bound {a : ℕ → ℝ} {l n : ℕ} {m A : ℝ}
    (hm : 0 < m) (hA : 0 ≤ A) (hLow : m ≤ (l : ℝ))
    (hPrefix : ∀ k ≤ n, |∑ j ∈ range (k + 1), a j| ≤ A * Real.sqrt m)
    {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) :
    ‖(Complex.cosh z)⁻¹ * (realShiftedBlockPolynomial a l n).eval₂ Complex.ofRealHom (Complex.tanh z)‖ ≤
      18 * A * Real.exp (((1 / 2) * Real.log m - z.re) -
        Real.exp (2 * ((1 / 2) * Real.log m - z.re)) / 4) := by
  rw [Polynomial.eval₂_eq_eval_map, realShiftedBlockPolynomial_map]
  exact block_shallow_abel_exponential_bound hm hA hLow (complex_prefix_bound_of_real hPrefix) hx hy

end KacSecondMomentLimitSet
