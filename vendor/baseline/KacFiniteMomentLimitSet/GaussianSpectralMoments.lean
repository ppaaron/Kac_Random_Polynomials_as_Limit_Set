import KacFiniteMomentLimitSet.GaussianSpectralFourier

set_option autoImplicit false

open MeasureTheory KacLimitSet2611 Set Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

noncomputable def gaussianSpectralJetIntegrand (n : ℕ) (t freq : ℝ) : ℂ :=
  (Complex.I * (freq : ℂ)) ^ n * Complex.exp (Complex.I * ((freq * t : ℝ) : ℂ)) * (gaussianSpectralDensity freq : ℂ)

noncomputable def gaussianSpectralJet (n : ℕ) (t : ℝ) : ℂ :=
  ∫ freq : ℝ, gaussianSpectralJetIntegrand n t freq

theorem gaussianSpectralJetIntegrand_norm (n : ℕ) (t freq : ℝ) :
    ‖gaussianSpectralJetIntegrand n t freq‖ = |freq| ^ n * gaussianSpectralDensity freq := by
  simp [gaussianSpectralJetIntegrand, norm_mul, norm_pow, Complex.norm_exp,
    abs_of_pos (gaussianSpectralDensity_positive freq)]

theorem gaussianSpectralJetIntegrand_continuous (n : ℕ) (t : ℝ) :
    Continuous (gaussianSpectralJetIntegrand n t) := by
  apply Continuous.mul
  · fun_prop
  · exact Complex.continuous_ofReal.comp gaussianSpectralDensity_continuous

theorem gaussianSpectralJetIntegrand_integrable (n : ℕ) (t : ℝ) : Integrable (gaussianSpectralJetIntegrand n t) := by
  exact (gaussianSpectralDensity_moment_integrable n).mono'
    (gaussianSpectralJetIntegrand_continuous n t).aestronglyMeasurable (ae_of_all _ (fun freq =>
      (gaussianSpectralJetIntegrand_norm n t freq).le))

theorem hasDerivAt_gaussianSpectralJetIntegrand (n : ℕ) (t freq : ℝ) :
    HasDerivAt (fun u => gaussianSpectralJetIntegrand n u freq) (gaussianSpectralJetIntegrand (n + 1) t freq) t := by
  have hExponent : HasDerivAt (fun u : ℝ => Complex.I * ((freq * u : ℝ) : ℂ)) (Complex.I * (freq : ℂ)) t := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id t).const_mul freq).ofReal_comp).const_mul Complex.I
  have h := ((Complex.hasDerivAt_exp _).comp t hExponent).const_mul ((Complex.I * (freq : ℂ)) ^ n)
  convert h.mul_const (gaussianSpectralDensity freq : ℂ) using 1
  dsimp only [gaussianSpectralJetIntegrand]
  rw [pow_succ]
  ring

theorem hasDerivAt_gaussianSpectralJet (n : ℕ) (t : ℝ) :
    HasDerivAt (gaussianSpectralJet n) (gaussianSpectralJet (n + 1) t) t := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u freq : ℝ => gaussianSpectralJetIntegrand n u freq)
    (F' := fun u freq : ℝ => gaussianSpectralJetIntegrand (n + 1) u freq)
    (bound := fun freq : ℝ => |freq| ^ (n + 1) * gaussianSpectralDensity freq)
    (s := univ) (x₀ := t) (mem_of_superset (univ_mem : (univ : Set ℝ) ∈ 𝓝 t) subset_rfl)
    (Eventually.of_forall (fun u => (gaussianSpectralJetIntegrand_integrable n u).aestronglyMeasurable))
    (gaussianSpectralJetIntegrand_integrable n t)
    (gaussianSpectralJetIntegrand_integrable (n + 1) t).aestronglyMeasurable
    (ae_of_all _ (fun freq _ _ => (gaussianSpectralJetIntegrand_norm (n + 1) _ freq).le))
    (gaussianSpectralDensity_moment_integrable (n + 1))
    (ae_of_all _ (fun freq u _ => hasDerivAt_gaussianSpectralJetIntegrand n u freq))
  exact h.2

theorem gaussianSpectralJet_eq_iteratedDeriv (n : ℕ) :
    gaussianSpectralJet n = iteratedDeriv n (fun t : ℝ => (((Real.cosh t)⁻¹ : ℝ) : ℂ)) := by
  induction n with
  | zero =>
    rw [iteratedDeriv_zero]
    funext t
    simpa only [gaussianSpectralJet, gaussianSpectralJetIntegrand, pow_zero, one_mul] using gaussianSpectralFourier_eq_sech t
  | succ n ih =>
    rw [iteratedDeriv_succ, ← ih]
    funext t
    exact (hasDerivAt_gaussianSpectralJet n t).deriv.symm

end KacFiniteMomentLimitSet
