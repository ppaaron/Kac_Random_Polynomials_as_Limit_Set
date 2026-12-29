import KacLimitSet2611.GaussianRegressionLaw

/-! The regression identity for all derivatives at the conditioned locations.
The derivative evaluation is a measurable functional of the process values. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace KacLimitSet2611

theorem analyticAt_shifted_tanh (a u : ℝ) :
    AnalyticAt ℝ (fun t => Real.tanh (t - a)) u := by
  have h : AnalyticAt ℝ (fun t : ℝ => t - a) u :=
    (show AnalyticAt ℝ (id : ℝ → ℝ) u from analyticAt_id).sub analyticAt_const
  exact (analyticAt_real_tanh (u - a)).comp (f := fun t => t - a) (x := u) h

theorem analyticAt_sechRegressionFactor (s : List ℝ) (u : ℝ) :
    AnalyticAt ℝ (sechRegressionFactor s) u := by
  induction s with
  | nil => exact analyticAt_const
  | cons a s ih => exact (analyticAt_shifted_tanh a u).mul ih

theorem analyticAt_sechRegressionCoefficient (s : List ℝ) (a u : ℝ) :
    AnalyticAt ℝ (sechRegressionCoefficient s a) u := by
  have hs : AnalyticAt ℝ (fun t : ℝ => t - a) u :=
    (show AnalyticAt ℝ (id : ℝ → ℝ) u from analyticAt_id).sub analyticAt_const
  have h : AnalyticAt ℝ (fun t => (Real.cosh (t - a))⁻¹) u :=
    ((Real.analyticAt_cosh (x := u - a)).inv (Real.cosh_pos _).ne').comp
      (f := fun t => t - a) (x := u) hs
  change AnalyticAt ℝ (fun t => (sechRegressionFactor s t /
    sechRegressionFactor s a) * (Real.cosh (t - a))⁻¹) u
  simp only [div_eq_mul_inv]
  exact ((analyticAt_sechRegressionFactor s u).mul analyticAt_const).mul h

theorem analyticAt_gaussianRegression (s : List ℝ) (ω : ℕ → ℝ) (u : ℝ) :
    AnalyticAt ℝ (fun t => gaussianRegression s t ω) u := by
  induction s with
  | nil => exact gaussianRegularProcess_analytic ω u (mem_univ u)
  | cons a s ih => exact ih.sub ((analyticAt_sechRegressionCoefficient s a u).mul analyticAt_const)

theorem sechRegressionFactor_eq_mul_erase {s : List ℝ} {a : ℝ} (ha : a ∈ s) (u : ℝ) :
    sechRegressionFactor s u = Real.tanh (u - a) * sechRegressionFactor (s.erase a) u :=
  (List.prod_map_erase (fun b => Real.tanh (u - b)) ha).symm

theorem sechRegressionFactor_at_site {s : List ℝ} {a : ℝ} (ha : a ∈ s) :
    sechRegressionFactor s a = 0 := by
  rw [sechRegressionFactor_eq_mul_erase ha, sub_self, Real.tanh_zero, zero_mul]

theorem sechRegressionFactor_deriv_at_site {s : List ℝ} {a : ℝ} (ha : a ∈ s) :
    deriv (sechRegressionFactor s) a = sechRegressionFactor (s.erase a) a := by
  have hd : HasDerivAt (fun t : ℝ => t - a) 1 a := (hasDerivAt_id a).sub_const a
  have h0 := (hasDerivAt_tanh_reciprocal (a - a)).comp a (h := fun t => t - a) hd
  have hT : HasDerivAt (fun t => Real.tanh (t - a)) 1 a := by
    simpa only [Function.comp_apply, sub_self, Real.cosh_zero, inv_one, one_pow, mul_one] using h0
  have h := hT.mul (analyticAt_sechRegressionFactor (s.erase a) a).differentiableAt.hasDerivAt
  rw [show sechRegressionFactor s =
      fun t => Real.tanh (t - a) * sechRegressionFactor (s.erase a) t from
    funext (sechRegressionFactor_eq_mul_erase ha)]
  simpa only [sub_self, Real.tanh_zero, one_mul, zero_mul, add_zero] using h.deriv

noncomputable def sampledPathDerivative (u : ℝ) (f : ℝ → ℝ) : ℝ :=
  limUnder atTop (fun n => (differenceStep n)⁻¹ * (f (u + differenceStep n) - f u))

theorem measurable_sampledPathDerivative (u : ℝ) : Measurable (sampledPathDerivative u) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.limUnder
  intro n
  exact (measurable_const.mul ((measurable_pi_apply (u + differenceStep n)).sub
    (measurable_pi_apply u))).stronglyMeasurable

theorem sampledPathDerivative_eq_deriv {f : ℝ → ℝ} {u : ℝ} (hf : DifferentiableAt ℝ f u) :
    sampledPathDerivative u f = deriv f u := by
  exact (by simpa only [smul_eq_mul] using
    (tendsto_path_differenceQuotient hf.hasDerivAt).limUnder_eq)

theorem gaussianRegression_derivatives_independent {ι : Type*} (s : List ℝ) (hs : s.Nodup)
    (u : ι → ℝ) :
    IndepFun (fun ω i => deriv (fun t => gaussianRegression s t ω) (u i))
      (fun ω (v : {v : ℝ // v ∈ s}) => gaussianRegularProcess v.val ω)
      gaussianCoefficientMeasure := by
  let D : (ℝ → ℝ) → ι → ℝ := fun f i => sampledPathDerivative (u i) f
  have hmD : Measurable D := measurable_pi_lambda _ (fun i => measurable_sampledPathDerivative (u i))
  have h := (gaussianRegression_independent_observations s hs).comp hmD measurable_id
  have he : D ∘ (fun ω t => gaussianRegression s t ω) =
      (fun ω i => deriv (fun t => gaussianRegression s t ω) (u i)) := by
    funext ω i
    exact sampledPathDerivative_eq_deriv (analyticAt_gaussianRegression s ω (u i)).differentiableAt
  rw [he] at h
  exact h

theorem gaussianRegression_derivatives_at_sites_map_eq {ι : Type*}
    (s : List ℝ) (hs : s.Nodup) (u : ι → ℝ) (hu : ∀ i, u i ∈ s) :
    gaussianCoefficientMeasure.map (fun ω i => deriv (fun t => gaussianRegression s t ω) (u i)) =
      gaussianCoefficientMeasure.map (fun ω i =>
        sechRegressionFactor (s.erase (u i)) (u i) * gaussianRegularProcess (u i) ω) := by
  let D : (ℝ → ℝ) → ι → ℝ := fun f i => sampledPathDerivative (u i) f
  have hmD : Measurable D := measurable_pi_lambda _ (fun i => measurable_sampledPathDerivative (u i))
  have hmR : Measurable (fun ω t => gaussianRegression s t ω) :=
    measurable_pi_lambda _ (measurable_gaussianRegression s)
  have hmS : Measurable (fun ω t => sechRegressionFactor s t * gaussianRegularProcess t ω) :=
    measurable_pi_lambda _ (fun t => measurable_const.mul (measurable_gaussianRegularProcess t))
  have h := congrArg (Measure.map D) (gaussianRegression_map_eq_factored s hs)
  rw [Measure.map_map hmD hmR, Measure.map_map hmD hmS] at h
  have heR : D ∘ (fun ω t => gaussianRegression s t ω) =
      (fun ω i => deriv (fun t => gaussianRegression s t ω) (u i)) := by
    funext ω i
    exact sampledPathDerivative_eq_deriv (analyticAt_gaussianRegression s ω (u i)).differentiableAt
  have heS : D ∘ (fun ω t => sechRegressionFactor s t * gaussianRegularProcess t ω) =
      (fun ω i => sechRegressionFactor (s.erase (u i)) (u i) * gaussianRegularProcess (u i) ω) := by
    funext ω i
    have hf := ((analyticAt_sechRegressionFactor s (u i)).differentiableAt.hasDerivAt).mul
      (gaussianRegularDeriv_hasDerivAt (u i) ω)
    change HasDerivAt (fun t => sechRegressionFactor s t * gaussianRegularProcess t ω) _ (u i) at hf
    change sampledPathDerivative (u i) (fun t => sechRegressionFactor s t * gaussianRegularProcess t ω) = _
    rw [sampledPathDerivative_eq_deriv hf.differentiableAt, hf.deriv, sechRegressionFactor_at_site (hu i),
      sechRegressionFactor_deriv_at_site (hu i), zero_mul, add_zero]
  rwa [heR, heS] at h

end KacLimitSet2611
