import KacLimitSet2611.GaussianRegularVersion
import KacLimitSet2611.SechHilbertDeriv
import KacLimitSet2611.PathDerivative

/-! The derivative of the concrete Gaussian path and its L² representative. -/

open MeasureTheory ProbabilityTheory

namespace KacLimitSet2611

noncomputable def gaussianSechDerivL2 (u : ℝ) : Lp ℝ 2 gaussianCoefficientMeasure :=
  ∑' n, sechFeatureDeriv n u • gaussianCoefficientL2 n

theorem hasDerivAt_gaussianSechL2 (u : ℝ) :
    HasDerivAt gaussianSechL2 (gaussianSechDerivL2 u) u :=
  hasDerivAt_sechHilbertSeries gaussianCoefficientL2
    (fun n => (gaussianCoefficientL2_orthonormal.norm_eq_one n).le) u

noncomputable def gaussianRegularDeriv (u : ℝ) (ω : ℕ → ℝ) : ℝ :=
  deriv (fun t => gaussianRegularProcess t ω) u

theorem gaussianRegularDeriv_hasDerivAt (u : ℝ) (ω : ℕ → ℝ) :
    HasDerivAt (fun t => gaussianRegularProcess t ω) (gaussianRegularDeriv u ω) u :=
  (gaussianRegularProcess_analytic ω u (Set.mem_univ u)).differentiableAt.hasDerivAt

theorem gaussianRegularDeriv_analytic (ω : ℕ → ℝ) :
    AnalyticOnNhd ℝ (fun u => gaussianRegularDeriv u ω) Set.univ :=
  fun u hu => (gaussianRegularProcess_analytic ω u hu).deriv

theorem measurable_gaussianRegularDeriv_joint :
    Measurable (fun p : ℝ × (ℕ → ℝ) => gaussianRegularDeriv p.1 p.2) :=
  measurable_path_deriv_joint gaussianRegularProcess measurable_gaussianRegularProcess_joint
    (fun ω u => (gaussianRegularDeriv_hasDerivAt u ω).differentiableAt)

theorem measurable_gaussianRegularDeriv (u : ℝ) : Measurable (gaussianRegularDeriv u) :=
  Measurable.comp
    (g := fun p : ℝ × (ℕ → ℝ) => gaussianRegularDeriv p.1 p.2)
    (f := fun ω : ℕ → ℝ => (u,ω)) measurable_gaussianRegularDeriv_joint
    (measurable_const.prodMk measurable_id)

theorem gaussianSechL2_ae_regular (u : ℝ) :
    gaussianSechL2 u =ᵐ[gaussianCoefficientMeasure] gaussianRegularProcess u :=
  (gaussianAnalyticProcess_ae u).symm.trans
    (gaussianRegularProcess_ae_path.mono (fun _ h => (h u).symm))

theorem gaussianSechDerivL2_ae_regular (u : ℝ) :
    gaussianSechDerivL2 u =ᵐ[gaussianCoefficientMeasure] gaussianRegularDeriv u :=
  l2_derivative_ae_of_path_derivative gaussianSechL2 gaussianRegularProcess u
    (gaussianSechDerivL2 u) (hasDerivAt_gaussianSechL2 u)
    (fun ω => (gaussianRegularDeriv_hasDerivAt u ω).differentiableAt) gaussianSechL2_ae_regular

theorem memLp_gaussianRegularDeriv (u : ℝ) :
    MemLp (gaussianRegularDeriv u) 2 gaussianCoefficientMeasure :=
  (memLp_congr_ae (gaussianSechDerivL2_ae_regular u)).mp (Lp.memLp (gaussianSechDerivL2 u))

end KacLimitSet2611
