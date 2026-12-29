import KacFiniteMomentLimitSet.ComplexPolynomialEuler
import KacFiniteMomentLimitSet.GaussianComplexEuler

set_option autoImplicit false

open Polynomial Finset Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem complexTanhEulerIteration_analytic (j : ℕ) {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hc : Complex.cosh z ≠ 0) :
    AnalyticAt ℂ (complexTanhEulerIteration j f) z := by
  have hA : AnalyticAt ℂ (fun w => Complex.tanh w * Complex.cosh w ^ 2) z :=
    (Complex.analyticAt_sinh.div Complex.analyticAt_cosh hc).mul (Complex.analyticAt_cosh.pow 2)
  induction j with
  | zero => exact hf
  | succ j ih => exact hA.mul ih.deriv

theorem complexTanhEulerIteration_add (j : ℕ) {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) (hc : Complex.cosh z ≠ 0) :
    complexTanhEulerIteration j (f + g) z =
      complexTanhEulerIteration j f z + complexTanhEulerIteration j g z := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    have he : complexTanhEulerIteration j (f + g) =ᶠ[𝓝 z]
        (complexTanhEulerIteration j f + complexTanhEulerIteration j g) := by
      filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt,
        Complex.continuous_cosh.continuousAt.eventually_ne hc] with w hfw hgw hcw
      exact ih hfw hgw hcw
    have hd := (complexTanhEulerIteration_analytic j hf hc).differentiableAt.hasDerivAt.add
      (complexTanhEulerIteration_analytic j hg hc).differentiableAt.hasDerivAt
    simp only [complexTanhEulerIteration]
    rw [he.deriv_eq, hd.deriv]
    ring

theorem complexTanhEulerIteration_const_mul (j : ℕ) (c : ℂ) {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hc : Complex.cosh z ≠ 0) :
    complexTanhEulerIteration j (fun w => c * f w) z = c * complexTanhEulerIteration j f z := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    have he : complexTanhEulerIteration j (fun w => c * f w) =ᶠ[𝓝 z]
        (fun w => c * complexTanhEulerIteration j f w) := by
      filter_upwards [hf.eventually_analyticAt,
        Complex.continuous_cosh.continuousAt.eventually_ne hc] with w hfw hcw
      exact ih hfw hcw
    have hd := (complexTanhEulerIteration_analytic j hf hc).differentiableAt.hasDerivAt.const_mul c
    simp only [complexTanhEulerIteration]
    rw [he.deriv_eq, hd.deriv]
    ring

theorem complexPolynomialTanhEuler_analytic (k : ℕ) (P : ℝ[X]) {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hc : Complex.cosh z ≠ 0) :
    AnalyticAt ℂ (complexPolynomialTanhEuler k P f) z :=
  (range (k + 1)).analyticAt_fun_sum (fun j _ =>
    analyticAt_const.mul (complexTanhEulerIteration_analytic j hf hc))

theorem complexPolynomialTanhEuler_add_function (k : ℕ) (P : ℝ[X]) {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) (hc : Complex.cosh z ≠ 0) :
    complexPolynomialTanhEuler k P (f + g) z =
      complexPolynomialTanhEuler k P f z + complexPolynomialTanhEuler k P g z := by
  simp only [complexPolynomialTanhEuler, complexTanhEulerIteration_add _ hf hg hc, mul_add, sum_add_distrib]

theorem complexPolynomialTanhEuler_sub_polynomial (k : ℕ) (P Q : ℝ[X]) (f : ℂ → ℂ) (z : ℂ) :
    complexPolynomialTanhEuler k (P - Q) f z =
      complexPolynomialTanhEuler k P f z - complexPolynomialTanhEuler k Q f z := by
  simp only [complexPolynomialTanhEuler, coeff_sub, Complex.ofReal_sub, sub_mul, sum_sub_distrib]

theorem complexPolynomialTanhEuler_mul_C (k : ℕ) (P : ℝ[X]) (r : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    complexPolynomialTanhEuler k (P * C r) f z = (r : ℂ) * complexPolynomialTanhEuler k P f z := by
  simp only [complexPolynomialTanhEuler, coeff_mul_C, Complex.ofReal_mul, mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem complexPolynomialTanhEuler_succ_padding {k : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ k)
    (f : ℂ → ℂ) (z : ℂ) :
    complexPolynomialTanhEuler (k + 1) P f z = complexPolynomialTanhEuler k P f z := by
  unfold complexPolynomialTanhEuler
  rw [sum_range_succ, coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k + 1)]
  simp only [Complex.ofReal_zero, zero_mul, add_zero]

theorem complexPolynomialTanhEuler_mul_X (k : ℕ) (P : ℝ[X]) {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hc : Complex.cosh z ≠ 0) :
    complexPolynomialTanhEuler (k + 1) (P * X) f z =
      (Complex.tanh z * Complex.cosh z ^ 2) * deriv (complexPolynomialTanhEuler k P f) z := by
  have hd := HasDerivAt.fun_sum (u := range (k + 1)) (fun j _ =>
    (complexTanhEulerIteration_analytic j hf hc).differentiableAt.hasDerivAt.const_mul (P.coeff j : ℂ))
  change _ = (Complex.tanh z * Complex.cosh z ^ 2) *
    deriv (fun w => ∑ j ∈ range (k + 1), (P.coeff j : ℂ) * complexTanhEulerIteration j f w) z
  rw [hd.deriv]
  unfold complexPolynomialTanhEuler
  rw [sum_range_succ']
  simp only [coeff_mul_X, coeff_mul_X_zero, Complex.ofReal_zero, zero_mul, add_zero,
    complexTanhEulerIteration, mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem complexPolynomialTanhEuler_mul_factor {k : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ k)
    (r : ℝ) {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hc : Complex.cosh z ≠ 0) :
    complexPolynomialTanhEuler (k + 1) (P * (X - C r)) f z =
      (Complex.tanh z * Complex.cosh z ^ 2) * deriv (complexPolynomialTanhEuler k P f) z -
        (r : ℂ) * complexPolynomialTanhEuler k P f z := by
  rw [mul_sub, complexPolynomialTanhEuler_sub_polynomial, complexPolynomialTanhEuler_mul_X k P hf hc,
    complexPolynomialTanhEuler_mul_C, complexPolynomialTanhEuler_succ_padding hP]

end KacFiniteMomentLimitSet
