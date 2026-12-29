import KacFiniteMomentLimitSet.EulerTransportPolynomials
import KacFiniteMomentLimitSet.GaussianSechSmooth

set_option autoImplicit false

open Polynomial MeasureTheory KacLimitSet2611 Set
open scoped ContDiff

namespace KacFiniteMomentLimitSet

noncomputable def eulerTransportCoefficientDerivative (j q : ℕ) (u : ℝ) : ℝ :=
  ((2 * j + 1 : ℕ) : ℝ) * Real.cosh u ^ (2 * j) * Real.sinh u *
      (eulerTransportPolynomial j q).eval (Real.tanh u) +
    Real.cosh u ^ (2 * j + 1) *
      ((derivative (eulerTransportPolynomial j q)).eval (Real.tanh u) * (Real.cosh u)⁻¹ ^ 2)

theorem hasDerivAt_eulerTransportCoefficient (j q : ℕ) (u : ℝ) :
    HasDerivAt (eulerTransportCoefficient j q) (eulerTransportCoefficientDerivative j q u) u := by
  have hEval := ((eulerTransportPolynomial j q).hasDerivAt (Real.tanh u)).comp u
    (hasDerivAt_tanh_reciprocal u)
  have h := ((Real.hasDerivAt_cosh u).pow (2 * j + 1)).mul hEval
  exact h

theorem eulerTransportCoefficient_contDiff (j q : ℕ) :
    ContDiff ℝ ∞ (eulerTransportCoefficient j q) := by
  have hTanh : ContDiff ℝ ∞ Real.tanh := by
    rw [show Real.tanh = (fun u => Real.sinh u / Real.cosh u) from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.contDiff_sinh.div Real.contDiff_cosh (fun u => (Real.cosh_pos u).ne')
  have hPoly : ContDiff ℝ ∞ (fun x : ℝ => (eulerTransportPolynomial j q).eval x) := by
    simpa only [coe_aeval_eq_eval] using (eulerTransportPolynomial j q).contDiff_aeval ∞
  exact (Real.contDiff_cosh.pow (2 * j + 1)).mul (hPoly.comp hTanh)

theorem eulerTransportCoefficient_succ (j q : ℕ) (u : ℝ) :
    eulerTransportCoefficient (j + 1) q u =
      (Real.tanh u * Real.cosh u ^ 2) * eulerTransportCoefficientDerivative j q u +
        if q = 0 then 0 else
          (Real.tanh u * Real.cosh u ^ 2) * eulerTransportCoefficient j (q - 1) u := by
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hs : Real.sinh u = Real.tanh u * Real.cosh u := by
    rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ hc]
  simp only [eulerTransportCoefficient, eulerTransportCoefficientDerivative,
    eulerTransportPolynomial_eval_succ]
  rw [hs, show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add,
    show Real.cosh u ^ (2 * j + 1) = Real.cosh u ^ (2 * j) * Real.cosh u from pow_succ _ _]
  have ht : Real.cosh u ^ 2 * (1 - Real.tanh u ^ 2) = 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    nlinarith only [Real.cosh_sq_sub_sinh_sq u]
  by_cases hq : q = 0
  · subst q
    simp only [ite_true]
    field_simp
    linear_combination (Real.cosh u ^ (2 * j) * Real.cosh u * Real.tanh u *
      (derivative (eulerTransportPolynomial j 0)).eval (Real.tanh u)) * ht
  · simp only [if_neg hq]
    field_simp
    linear_combination (Real.tanh u *
      (derivative (eulerTransportPolynomial j q)).eval (Real.tanh u)) * ht

end KacFiniteMomentLimitSet
