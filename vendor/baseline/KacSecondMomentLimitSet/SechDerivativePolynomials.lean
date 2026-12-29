import KacFiniteMomentLimitSet.GaussianSpectralMoments
import KacLimitSet2611.SechFeatureDeriv
import KacLimitSet2611.PressureKernel

set_option autoImplicit false

open Polynomial Set KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

noncomputable def sechDerivativePolynomial : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => (1 - X ^ 2) * (sechDerivativePolynomial n).derivative - X * sechDerivativePolynomial n

theorem sech_square_identity (x : ℝ) : (Real.cosh x)⁻¹ ^ 2 = 1 - Real.tanh x ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos x).ne']
  nlinarith only [Real.cosh_sq_sub_sinh_sq x]

theorem hasDerivAt_sech_polynomial_section (P : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun t => (Real.cosh t)⁻¹ * P.eval (Real.tanh t))
      ((Real.cosh x)⁻¹ * (((1 - X ^ 2) * P.derivative - X * P).eval (Real.tanh x))) x := by
  have hP := (P.hasDerivAt (Real.tanh x)).comp x (hasDerivAt_tanh_reciprocal x)
  convert (hasDerivAt_sech_reciprocal x).mul hP using 1
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X, sech_square_identity, Function.comp_apply]
  ring

theorem gaussianSpectralJet_sech_polynomial (n : ℕ) (x : ℝ) :
    gaussianSpectralJet n x = (((Real.cosh x)⁻¹ * (sechDerivativePolynomial n).eval (Real.tanh x) : ℝ) : ℂ) := by
  induction n generalizing x with
  | zero =>
    simpa only [gaussianSpectralJet, gaussianSpectralJetIntegrand, pow_zero, one_mul,
      sechDerivativePolynomial, Polynomial.eval_one, mul_one] using gaussianSpectralFourier_eq_sech x
  | succ n ih =>
    have hFirst := hasDerivAt_gaussianSpectralJet n x
    have hEq : (fun t : ℝ => (((Real.cosh t)⁻¹ * (sechDerivativePolynomial n).eval (Real.tanh t) : ℝ) : ℂ)) =ᶠ[𝓝 x]
        gaussianSpectralJet n := Filter.Eventually.of_forall (fun t => (ih t).symm)
    have hSecond := (hasDerivAt_sech_polynomial_section (sechDerivativePolynomial n) x).ofReal_comp
    exact (hFirst.congr_of_eventuallyEq hEq).unique hSecond

theorem polynomial_uniform_abs_on_unit_interval (P : ℝ[X]) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, |x| ≤ 1 → |P.eval x| ≤ M := by
  have hCont : Continuous (fun x : ℝ => |P.eval x|) := by fun_prop
  obtain ⟨x, hx, hMax⟩ := (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)).exists_isMaxOn
    (show (Icc (-1 : ℝ) 1).Nonempty from ⟨0, by norm_num⟩) hCont.continuousOn
  refine ⟨max 1 |P.eval x|, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro y hy
  exact (hMax (abs_le.mp hy)).trans (le_max_right _ _)

theorem gaussianSpectralJet_exponential_decay (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖gaussianSpectralJet n x‖ ≤ C * Real.exp (-|x|) := by
  obtain ⟨M, hM, hBound⟩ := polynomial_uniform_abs_on_unit_interval (sechDerivativePolynomial n)
  refine ⟨2 * M, mul_pos (by norm_num) hM, ?_⟩
  intro x
  rw [gaussianSpectralJet_sech_polynomial, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.mpr (Real.cosh_pos x))]
  have hh := mul_le_mul (inv_cosh_le_exp_abs x) (hBound _ (Real.abs_tanh_lt_one x).le)
    (abs_nonneg _) (by positivity : 0 ≤ 2 * Real.exp (-|x|))
  exact hh.trans_eq (by ring)

end KacSecondMomentLimitSet
