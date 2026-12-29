import KacFiniteMomentLimitSet.ComplexEulerTransportDerivative
import KacFiniteMomentLimitSet.FilteredComplexCoefficientAnalytic

set_option autoImplicit false

open Polynomial Finset Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem complexEulerTransportCoefficient_sum_succ (j : ℕ) {z : ℂ}
    (hc : Complex.cosh z ≠ 0) (v : ℕ → ℂ) :
    (∑ q ∈ range (j + 2), complexEulerTransportCoefficient (j + 1) q z * v q) =
      (Complex.tanh z * Complex.cosh z ^ 2) *
        (∑ q ∈ range (j + 1),
          (complexEulerTransportCoefficient j q z * v (q + 1) +
            complexEulerTransportCoefficientDerivative j q z * v q)) := by
  simp_rw [complexEulerTransportCoefficient_succ j _ hc, add_mul]
  rw [sum_add_distrib]
  have hFirst :
      (∑ q ∈ range (j + 2), ((Complex.tanh z * Complex.cosh z ^ 2) *
        complexEulerTransportCoefficientDerivative j q z) * v q) =
      (∑ q ∈ range (j + 1), ((Complex.tanh z * Complex.cosh z ^ 2) *
        complexEulerTransportCoefficientDerivative j q z) * v q) := by
    rw [show j + 2 = (j + 1) + 1 by omega, sum_range_succ,
      complexEulerTransportCoefficientDerivative_above_order j (j + 1) (by omega), mul_zero, zero_mul, add_zero]
  rw [hFirst]
  have hSecond :
      (∑ q ∈ range (j + 2), (if q = 0 then 0 else
        (Complex.tanh z * Complex.cosh z ^ 2) * complexEulerTransportCoefficient j (q - 1) z) * v q) =
      (∑ q ∈ range (j + 1), ((Complex.tanh z * Complex.cosh z ^ 2) *
        complexEulerTransportCoefficient j q z) * v (q + 1)) := by
    rw [show j + 2 = (j + 1) + 1 by omega, sum_range_succ']
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, ite_true, zero_mul, add_zero]
  rw [hSecond, mul_sum]
  simp only [mul_add, mul_assoc, sum_add_distrib]
  exact add_comm _ _

noncomputable def complexTanhEulerIteration : ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, f => f
  | j + 1, f => fun z => Complex.tanh z * Complex.cosh z ^ 2 * deriv (complexTanhEulerIteration j f) z

theorem analyticAt_iteratedDeriv_complex {H : ℂ → ℂ} {z : ℂ} (hH : AnalyticAt ℂ H z) (q : ℕ) :
    AnalyticAt ℂ (iteratedDeriv q H) z := by
  induction q with
  | zero => simpa only [iteratedDeriv_zero] using hH
  | succ q ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem complexTanhEulerIteration_cosh_jets (j : ℕ) {H : ℂ → ℂ} {z : ℂ}
    (hH : AnalyticAt ℂ H z) (hc : Complex.cosh z ≠ 0) :
    complexTanhEulerIteration j (fun w => Complex.cosh w * H w) z =
      ∑ q ∈ range (j + 1), complexEulerTransportCoefficient j q z * iteratedDeriv q H z := by
  induction j generalizing z with
  | zero =>
    simp only [complexTanhEulerIteration, Nat.zero_add, sum_range_one, complexEulerTransportCoefficient,
      eulerTransportPolynomial, ite_true, map_one, mul_one, pow_one, Nat.mul_zero, iteratedDeriv_zero]
  | succ j ih =>
    have hEq : complexTanhEulerIteration j (fun w => Complex.cosh w * H w) =ᶠ[𝓝 z]
        (fun w => ∑ q ∈ range (j + 1), complexEulerTransportCoefficient j q w * iteratedDeriv q H w) := by
      have hCosh : ∀ᶠ w : ℂ in 𝓝 z, Complex.cosh w ≠ 0 :=
        Complex.continuous_cosh.continuousAt.eventually_ne hc
      filter_upwards [hH.eventually_analyticAt, hCosh] with w hHw hcW
      exact ih hHw hcW
    have hSum := HasDerivAt.fun_sum (u := range (j + 1)) (fun q _ =>
      (hasDerivAt_complexEulerTransportCoefficient j q hc).mul
        ((analyticAt_iteratedDeriv_complex hH q).differentiableAt.hasDerivAt))
    have hDeriv := hSum.congr_of_eventuallyEq hEq
    rw [complexTanhEulerIteration]
    dsimp only
    rw [hDeriv.deriv]
    rw [complexEulerTransportCoefficient_sum_succ j hc]
    apply congrArg ((Complex.tanh z * Complex.cosh z ^ 2) * ·)
    apply sum_congr rfl
    intro q _
    rw [iteratedDeriv_succ]
    ring

end KacFiniteMomentLimitSet
