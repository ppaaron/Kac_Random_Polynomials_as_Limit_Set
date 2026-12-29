import KacLimitSet2611.GaussianRegressionLaw

/-! Reconstruction of the path from an independent standard Gaussian observation
and the one-site regression residual. -/

open MeasureTheory ProbabilityTheory Set

namespace KacLimitSet2611

noncomputable def gaussianOneSiteReconstruction (a : ℝ) (p : ℝ × (ℕ → ℝ)) (t : ℝ) : ℝ :=
  sechCovariance t a * p.1 + Real.tanh (t-a) * gaussianRegularProcess t p.2

theorem measurable_gaussianOneSiteReconstruction (a : ℝ) :
    Measurable (gaussianOneSiteReconstruction a) := by
  apply measurable_pi_lambda
  intro t
  exact (measurable_const.mul measurable_fst).add
    (measurable_const.mul ((measurable_gaussianRegularProcess t).comp measurable_snd))

theorem gaussianOneSiteReconstruction_eq_sech_mul (a t : ℝ) (p : ℝ × (ℕ → ℝ)) :
    gaussianOneSiteReconstruction a p t =
      sechCovariance t a * (p.1 + Real.sinh (t-a) * gaussianRegularProcess t p.2) := by
  simp only [gaussianOneSiteReconstruction, sechCovariance, Real.tanh_eq_sinh_div_cosh, div_eq_mul_inv]
  ring

theorem gaussianOneSiteReconstruction_at_site (a : ℝ) (p : ℝ × (ℕ → ℝ)) :
    gaussianOneSiteReconstruction a p a = p.1 := by
  simp [gaussianOneSiteReconstruction, sechCovariance_self]

theorem gaussianRegularProcess_map_oneSite_reconstruction (a : ℝ) :
    gaussianCoefficientMeasure.map (fun ω t => gaussianRegularProcess t ω) =
      ((gaussianReal 0 1).prod gaussianCoefficientMeasure).map (gaussianOneSiteReconstruction a) := by
  let Y (ω : ℕ → ℝ) := gaussianRegularProcess a ω
  let R (ω : ℕ → ℝ) (t : ℝ) := gaussianRegression [a] t ω
  let S (ω : ℕ → ℝ) (t : ℝ) := Real.tanh (t-a) * gaussianRegularProcess t ω
  let T (p : ℝ × (ℝ → ℝ)) (t : ℝ) := sechCovariance t a * p.1 + p.2 t
  let i : {v : ℝ // v ∈ [a]} := ⟨a, by simp⟩
  have hY : Measurable Y := measurable_gaussianRegularProcess a
  have hR : Measurable R := measurable_pi_lambda _ (measurable_gaussianRegression [a])
  have hS : Measurable S := measurable_pi_lambda _ (fun t =>
    measurable_const.mul (measurable_gaussianRegularProcess t))
  have hT : Measurable T := measurable_pi_lambda _ (fun t =>
    (measurable_const.mul measurable_fst).add ((measurable_pi_apply t).comp measurable_snd))
  have hInd : IndepFun Y R gaussianCoefficientMeasure :=
    (gaussianRegression_independent_observations [a] (by simp)).symm.comp
      (measurable_pi_apply i) measurable_id
  have hYlaw : gaussianCoefficientMeasure.map Y = gaussianReal 0 1 :=
    (gaussianRegularProcess_standardLaw a).map_eq
  have hRlaw : gaussianCoefficientMeasure.map R = gaussianCoefficientMeasure.map S := by
    simpa only [R, S, sechRegressionFactor, List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, mul_one]
      using gaussianRegression_map_eq_factored [a] (by simp)
  have he : T ∘ (fun ω => (Y ω, R ω)) = fun ω t => gaussianRegularProcess t ω := by
    funext ω t
    change sechCovariance t a * gaussianRegularProcess a ω + gaussianRegression [a] t ω = _
    rw [gaussianRegression_cons]
    have hc : sechRegressionCoefficient [] a t = sechCovariance t a := by
      simp [sechRegressionCoefficient, sechRegressionFactor]
    rw [hc]
    change sechCovariance t a * gaussianRegularProcess a ω +
      (gaussianRegularProcess t ω - sechCovariance t a * gaussianRegularProcess a ω) = _
    ring
  calc
    _ = (gaussianCoefficientMeasure.map (fun ω => (Y ω, R ω))).map T := by
      rw [Measure.map_map hT (hY.prodMk hR), he]
    _ = ((gaussianReal 0 1).prod (gaussianCoefficientMeasure.map S)).map T := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hR.aemeasurable).mp hInd,
        hYlaw, hRlaw]
    _ = _ := by
      have hp := Measure.map_prod_map (gaussianReal 0 1) gaussianCoefficientMeasure measurable_id hS
      rw [Measure.map_id] at hp
      rw [hp, Measure.map_map hT (measurable_id.prodMap hS)]
      rfl

theorem integral_gaussianPath_eq_oneSite_reconstruction (a : ℝ) {F : (ℝ → ℝ) → ℝ}
    (hF : Measurable F) :
    (∫ ω, F (fun t => gaussianRegularProcess t ω) ∂gaussianCoefficientMeasure) =
      ∫ p, F (gaussianOneSiteReconstruction a p)
        ∂((gaussianReal 0 1).prod gaussianCoefficientMeasure) := by
  rw [← integral_map (measurable_pi_lambda _ measurable_gaussianRegularProcess).aemeasurable
    hF.aestronglyMeasurable, gaussianRegularProcess_map_oneSite_reconstruction a,
    integral_map (measurable_gaussianOneSiteReconstruction a).aemeasurable hF.aestronglyMeasurable]

end KacLimitSet2611
