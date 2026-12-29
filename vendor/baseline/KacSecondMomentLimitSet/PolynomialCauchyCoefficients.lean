import Mathlib

set_option autoImplicit false

open Polynomial Metric Set

namespace KacSecondMomentLimitSet

theorem polynomial_iteratedDeriv_eval (P : ℂ[X]) (n : ℕ) :
    iteratedDeriv n (fun z => P.eval z) = fun z => ((Polynomial.derivative^[n]) P).eval z := by
  induction n with
  | zero => simp only [iteratedDeriv_zero, Function.iterate_zero, id_eq]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    simp only [Polynomial.deriv, Function.iterate_succ_apply']

theorem polynomial_iteratedDeriv_factorial_taylor (P : ℂ[X]) (n : ℕ) (c : ℂ) :
    iteratedDeriv n (fun z => P.eval z) c = (n.factorial : ℂ) * (P.taylor c).coeff n := by
  rw [polynomial_iteratedDeriv_eval, Polynomial.taylor_coeff]
  have hh := congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℂ) (k := n)) P
  have he := congrArg (fun Q : ℂ[X] => Q.eval c) hh
  simpa [LinearMap.smul_apply] using he.symm

theorem polynomial_taylor_coefficient_cauchy_bound (P : ℂ[X]) {c : ℂ} {R M : ℝ}
    (hR : 0 < R) (hBound : ∀ z ∈ sphere c R, ‖P.eval z‖ ≤ M) (n : ℕ) :
    ‖(P.taylor c).coeff n‖ ≤ M / R ^ n := by
  have hf : DiffContOnCl ℂ (fun z => P.eval z) (ball c R) :=
    ⟨P.differentiableOn, P.continuous.continuousOn⟩
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hf hBound
  rw [polynomial_iteratedDeriv_factorial_taylor, norm_mul] at h
  have hNorm : ‖(n.factorial : ℂ)‖ = (n.factorial : ℝ) := by simp
  rw [hNorm] at h
  have hFac : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  apply (mul_le_mul_iff_right₀ hFac).mp
  convert h using 1 <;> ring

end KacSecondMomentLimitSet
