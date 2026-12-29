import KacSecondMomentLimitSet.AnalyticSechPolynomial
import KacSecondMomentLimitSet.RealBlockTaylor

set_option autoImplicit false

open Polynomial Set KacFiniteMomentLimitSet KacLimitSet2611

namespace KacSecondMomentLimitSet

theorem real_polynomial_sech_section_ofReal (P : ℝ[X]) (u : ℝ) :
    (Complex.cosh (u : ℂ))⁻¹ * P.eval₂ Complex.ofRealHom (Complex.tanh (u : ℂ)) =
      (((Real.cosh u)⁻¹ * P.eval (Real.tanh u) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_cosh, ← Complex.ofReal_tanh]
  rw [show (Real.tanh u : ℂ) = Complex.ofRealHom (Real.tanh u) from rfl, Polynomial.eval₂_at_apply]
  simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_inv, Complex.ofReal_mul]

theorem real_polynomial_sech_section_real (P : ℝ[X]) (u : ℝ) :
    ((Complex.cosh (u : ℂ))⁻¹ * P.eval₂ Complex.ofRealHom (Complex.tanh (u : ℂ))).im = 0 := by
  rw [real_polynomial_sech_section_ofReal, Complex.ofReal_im]

theorem realShiftedBlockPolynomial_eval (a : ℕ → ℝ) (l n : ℕ) (x : ℝ) :
    (realShiftedBlockPolynomial a l n).eval x = x ^ l * kacEval a n x := by
  simp only [realShiftedBlockPolynomial, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [kacPolynomial_eval]

end KacSecondMomentLimitSet
