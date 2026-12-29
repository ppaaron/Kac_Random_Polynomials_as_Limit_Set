import KacLimitSet2611.ReciprocalPolynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! All log-coordinate derivatives have the weighted power form
used by the reciprocal-origin comparison. -/
open scoped BigOperators

namespace KacLimitSet2611

noncomputable def kacLogCoordinateEval (ξ : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  kacEval ξ n (Real.exp (-t))

noncomputable def kacLogDerivativeWeight (t : ℝ) (q j : ℕ) : ℝ :=
  (j:ℝ)^q*Real.exp (-t*(j:ℝ))

theorem iteratedDeriv_kacLogCoordinateEval (ξ : ℕ → ℝ) (n q : ℕ) :
    iteratedDeriv q (kacLogCoordinateEval ξ n) = fun t =>
      (-1:ℝ)^q*(∑ j ∈ Finset.range (n+1),ξ j*kacLogDerivativeWeight t q j) := by
  have hraw (p : ℕ) : iteratedDeriv p (kacLogCoordinateEval ξ n) = fun t =>
      ∑ j ∈ Finset.range (n+1), (ξ j*(-(j:ℝ))^p)*Real.exp (-(j:ℝ)*t) := by
    induction p with
    | zero =>
      rw [iteratedDeriv_zero]
      funext t
      simp only [kacLogCoordinateEval,kacEval,pow_zero,mul_one]
      apply Finset.sum_congr rfl
      intro j _
      rw [←Real.exp_nat_mul]
      congr 2
      ring
    | succ p ih =>
      rw [iteratedDeriv_succ,ih]
      funext t
      have h (j : ℕ) :
          HasDerivAt (fun x : ℝ => (ξ j*(-(j:ℝ))^p)*Real.exp (-(j:ℝ)*x))
            ((ξ j*(-(j:ℝ))^(p+1))*Real.exp (-(j:ℝ)*t)) t := by
        have he := (((hasDerivAt_id t).const_mul (-(j:ℝ))).exp).const_mul (ξ j*(-(j:ℝ))^p)
        convert he using 1
        simp only [id,pow_succ]
        ring
      exact (HasDerivAt.fun_sum (fun j _ => h j)).deriv
  rw [hraw]
  funext t
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [kacLogDerivativeWeight,neg_pow,show -(j:ℝ)*t= -t*(j:ℝ) by ring]
  ring

end KacLimitSet2611
