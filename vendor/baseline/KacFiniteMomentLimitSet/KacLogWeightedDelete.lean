import KacLimitSet2611.KacLogDerivativeRolle

set_option autoImplicit false

open Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def logEulerDeleteCoefficient (c : ℝ) (ξ : ℕ → ℝ) (i : ℕ) : ℝ :=
  ((i : ℝ) - c) * ξ i

theorem kacLogCoordinateEval_eq_exp_sum (ξ : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    kacLogCoordinateEval ξ n t = ∑ i ∈ Finset.range (n + 1), ξ i * Real.exp (-t * (i : ℝ)) := by
  have h := congrFun (iteratedDeriv_kacLogCoordinateEval ξ n 0) t
  simpa only [iteratedDeriv_zero, pow_zero, one_mul, kacLogDerivativeWeight] using h

theorem kacLogCoordinateEval_delete (c : ℝ) (ξ : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    kacLogCoordinateEval (logEulerDeleteCoefficient c ξ) n t =
      (∑ i ∈ Finset.range (n + 1), ξ i * (i : ℝ) * Real.exp (-t * (i : ℝ))) -
        c * kacLogCoordinateEval ξ n t := by
  rw [kacLogCoordinateEval_eq_exp_sum, kacLogCoordinateEval_eq_exp_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [logEulerDeleteCoefficient]
  ring

theorem hasDerivAt_exp_mul_kacLogCoordinateEval (c : ℝ) (ξ : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun x => Real.exp (c * x) * kacLogCoordinateEval ξ n x)
      (-Real.exp (c * t) * kacLogCoordinateEval (logEulerDeleteCoefficient c ξ) n t) t := by
  have hD := hasDerivAt_iteratedDeriv_kacLogCoordinateEval ξ n 0 t
  simp only [iteratedDeriv_zero] at hD
  have hExp := ((hasDerivAt_id t).const_mul c).exp
  convert hExp.mul hD using 1
  rw [iteratedDeriv_kacLogCoordinateEval, kacLogCoordinateEval_delete]
  simp only [kacLogDerivativeWeight, pow_one, id_eq]
  ring

end KacFiniteMomentLimitSet
