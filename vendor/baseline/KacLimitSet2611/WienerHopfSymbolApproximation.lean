import KacLimitSet2611.LogWeightedApproximation
import KacLimitSet2611.WienerHopfSpectralMoments

/-! The same weighted polynomial approximation controls the actual symbol integral.
This also establishes logarithmic-integrand integrability for every real q > -1. -/

open Polynomial Finset MeasureTheory Set

namespace KacLimitSet2611

noncomputable def whSymbolMomentPolynomial (p : ℝ[X]) : ℝ :=
  ∑ n ∈ p.support, p.coeff n*whSpectralMoment n

noncomputable def whSymbolLogIntegral (q : ℝ) : ℝ :=
  (1/(2*Real.pi))*(∫ t : ℝ, Real.log (1+q*kacSpectralWeight t))

theorem integrable_weightedPolynomial_spectral (p : ℝ[X]) :
    Integrable (fun t => kacSpectralWeight t*p.eval (kacSpectralWeight t)) := by
  simp_rw [polynomial_mul_eval_eq_sum]
  exact integrable_finset_sum _ (fun n _ => (integrable_kacSpectralWeight_pow n).const_mul _)

theorem whSymbolMomentPolynomial_eq_integral (p : ℝ[X]) :
    whSymbolMomentPolynomial p = (1/(2*Real.pi))*
      (∫ t : ℝ, kacSpectralWeight t*p.eval (kacSpectralWeight t)) := by
  simp_rw [polynomial_mul_eval_eq_sum]
  rw [integral_finset_sum _ (fun n _ => (integrable_kacSpectralWeight_pow n).const_mul _)]
  simp only [integral_const_mul, mul_sum, whSymbolMomentPolynomial, whSpectralMoment]
  apply sum_congr rfl
  intro n _
  ring

theorem integrable_log_one_add_kacSpectralWeight (q : ℝ) (hq : -1 < q) :
    Integrable (fun t : ℝ => Real.log (1+q*kacSpectralWeight t)) := by
  obtain ⟨p,hp⟩ := exists_polynomial_log_weighted_approx q hq 1 (by norm_num)
  let F : ℝ → ℝ := fun t => kacSpectralWeight t*p.eval (kacSpectralWeight t)
  have hF : Integrable F := integrable_weightedPolynomial_spectral p
  have hc : Continuous (fun t : ℝ => Real.log (1+q*kacSpectralWeight t)) :=
    (continuous_const.add (continuous_const.mul continuous_kacSpectralWeight)).log
      (fun t => (one_add_mul_pos_of_unit_interval q _ hq
        ⟨(kacSpectralWeight_pos t).le, kacSpectralWeight_le_one t⟩).ne')
  apply (hF.norm.add integrable_kacSpectralWeight).mono' hc.aestronglyMeasurable
  exact ae_of_all _ (fun t => by
    have hb : ‖Real.log (1+q*kacSpectralWeight t)-F t‖ ≤ kacSpectralWeight t := by
      simpa only [F, Real.norm_eq_abs, one_mul] using hp (kacSpectralWeight t)
        ⟨(kacSpectralWeight_pos t).le, kacSpectralWeight_le_one t⟩
    calc
      _ ≤ ‖Real.log (1+q*kacSpectralWeight t)-F t‖+‖F t‖ := norm_le_norm_sub_add _ _
      _ ≤ kacSpectralWeight t+‖F t‖ := add_le_add hb (le_refl _)
      _ = _ := add_comm _ _)

theorem whSymbolLog_polynomial_error (q ε : ℝ) (hq : -1 < q) (p : ℝ[X])
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, |Real.log (1+q*t)-t*p.eval t| ≤ ε*t) :
    |whSymbolLogIntegral q-whSymbolMomentPolynomial p| ≤ ε/Real.pi := by
  let F : ℝ → ℝ := fun t => kacSpectralWeight t*p.eval (kacSpectralWeight t)
  have hF : Integrable F := integrable_weightedPolynomial_spectral p
  have hh := norm_integral_le_of_norm_le (μ := volume)
    (f := fun t => Real.log (1+q*kacSpectralWeight t)-F t)
    (integrable_kacSpectralWeight.const_mul ε) (ae_of_all _ (fun t => by
      simpa only [Real.norm_eq_abs, F] using hp (kacSpectralWeight t)
        ⟨(kacSpectralWeight_pos t).le, kacSpectralWeight_le_one t⟩))
  rw [Real.norm_eq_abs, integral_const_mul, integral_kacSpectralWeight,
    integral_sub (integrable_log_one_add_kacSpectralWeight q hq) hF] at hh
  rw [whSymbolMomentPolynomial_eq_integral]
  change |(1/(2*Real.pi))*(∫ t : ℝ, Real.log (1+q*kacSpectralWeight t))-
    (1/(2*Real.pi))*(∫ t : ℝ, F t)| ≤ _
  rw [← mul_sub, abs_mul, abs_of_pos (show 0 < 1/(2*Real.pi) by positivity)]
  apply (mul_le_mul_of_nonneg_left hh (show 0 ≤ 1/(2*Real.pi) by positivity)).trans_eq
  field_simp

theorem whSymbolLogIntegral_tilt (θ : ℝ) :
    whSymbolLogIntegral (Real.exp (2*θ)-1) = 2*kacPressure θ := by
  unfold whSymbolLogIntegral kacPressure kacPressureIntegrand
  ring

theorem integrable_kacPressureIntegrand_real (θ : ℝ) : Integrable (kacPressureIntegrand θ) := by
  apply integrable_log_one_add_kacSpectralWeight
  linarith [Real.exp_pos (2*θ)]

end KacLimitSet2611
