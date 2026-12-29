import KacLimitSet2611.GaussianJetLaw

/-! Covariances of the actual process and its derivative, computed by differentiating
the L² inner product. At a common time the value and derivative are independent
standard Gaussian random variables. -/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace KacLimitSet2611

theorem gaussianSechDerivL2_value_inner (u v : ℝ) :
    ⟪gaussianSechDerivL2 u, gaussianSechL2 v⟫ =
      -Real.tanh (u - v) * (Real.cosh (u - v))⁻¹ := by
  have h := (hasDerivAt_gaussianSechL2 u).inner ℝ (hasDerivAt_const u (gaussianSechL2 v))
  simp only [inner_zero_right, zero_add, gaussianSechL2_inner] at h
  have h' := (hasDerivAt_sech_reciprocal (u - v)).comp u ((hasDerivAt_id u).sub_const v)
  have he : HasDerivAt (fun t => (Real.cosh (t - v))⁻¹)
      (-Real.tanh (u - v) * (Real.cosh (u - v))⁻¹) u := by
    simpa only [Function.comp_apply, id_eq, mul_one] using h'
  exact h.deriv.symm.trans he.deriv

theorem gaussianSechDerivL2_inner (u v : ℝ) :
    ⟪gaussianSechDerivL2 u, gaussianSechDerivL2 v⟫ =
      ((Real.cosh (u - v))⁻¹ ^ 2 - Real.tanh (u - v) ^ 2) * (Real.cosh (u - v))⁻¹ := by
  have h := (hasDerivAt_const v (gaussianSechDerivL2 u)).inner ℝ (hasDerivAt_gaussianSechL2 v)
  simp only [inner_zero_left, add_zero, gaussianSechDerivL2_value_inner] at h
  have hd : HasDerivAt (fun t : ℝ => u - t) (-1) v := (hasDerivAt_id v).const_sub u
  have hc := (hasDerivAt_sech_reciprocal (u - v)).comp v hd
  have ht := (hasDerivAt_tanh_reciprocal (u - v)).comp v hd
  have hc' : HasDerivAt (fun t => (Real.cosh (u - t))⁻¹)
      (Real.tanh (u - v) * (Real.cosh (u - v))⁻¹) v := by
    simpa only [mul_neg, mul_one, neg_mul, neg_neg] using hc
  have ht' : HasDerivAt (fun t => Real.tanh (u - t))
      (-((Real.cosh (u - v))⁻¹ ^ 2)) v := by
    simpa only [mul_neg, mul_one] using ht
  have h' : HasDerivAt (fun t => -Real.tanh (u - t) * (Real.cosh (u - t))⁻¹)
      ((Real.cosh (u - v))⁻¹ ^ 2 * (Real.cosh (u - v))⁻¹ +
        (-Real.tanh (u - v)) * (Real.tanh (u - v) * (Real.cosh (u - v))⁻¹)) v := by
    simpa only [neg_neg, Pi.neg_apply] using ht'.neg.mul hc'
  rw [← h.deriv, h'.deriv]
  ring

theorem gaussianSechDerivL2_mean (u : ℝ) :
    (∫ ω, gaussianSechDerivL2 u ω ∂gaussianCoefficientMeasure) = 0 := by
  let one : Lp ℝ 2 gaussianCoefficientMeasure :=
    (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))
  have h := (hasDerivAt_const u one).inner ℝ (hasDerivAt_gaussianSechL2 u)
  simp only [inner_zero_left, add_zero] at h
  have he : (fun v => ⟪one, gaussianSechL2 v⟫) = fun _ => (0 : ℝ) := by
    funext v
    rw [show ⟪one, gaussianSechL2 v⟫ =
      ∫ ω, gaussianSechL2 v ω ∂gaussianCoefficientMeasure from (l2_integral_eq_inner_one _).symm]
    exact gaussianSechProcess_mean v
  rw [he] at h
  exact (l2_integral_eq_inner_one _).trans (h.deriv.symm.trans (hasDerivAt_const u (0 : ℝ)).deriv)

theorem covariance_congr_ae_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X X' Y Y' : Ω → ℝ} (hx : X =ᵐ[μ] X') (hy : Y =ᵐ[μ] Y') :
    covariance X Y μ = covariance X' Y' μ := by
  unfold covariance
  rw [integral_congr_ae hx, integral_congr_ae hy]
  apply integral_congr_ae
  filter_upwards [hx, hy] with ω h1 h2
  rw [h1, h2]

theorem gaussianRegularDeriv_mean (u : ℝ) :
    (∫ ω, gaussianRegularDeriv u ω ∂gaussianCoefficientMeasure) = 0 :=
  (integral_congr_ae (gaussianSechDerivL2_ae_regular u)).symm.trans (gaussianSechDerivL2_mean u)

theorem gaussianRegularDeriv_covariance_value (u v : ℝ) :
    covariance (gaussianRegularDeriv u) (gaussianRegularProcess v) gaussianCoefficientMeasure =
      -Real.tanh (u - v) * (Real.cosh (u - v))⁻¹ := by
  rw [← covariance_congr_ae_real (gaussianSechDerivL2_ae_regular u) (gaussianSechL2_ae_regular v),
    l2_covariance_eq, gaussianSechDerivL2_mean, zero_mul, sub_zero]
  exact gaussianSechDerivL2_value_inner u v

theorem gaussianRegularDeriv_covariance_deriv (u v : ℝ) :
    covariance (gaussianRegularDeriv u) (gaussianRegularDeriv v) gaussianCoefficientMeasure =
      ((Real.cosh (u - v))⁻¹ ^ 2 - Real.tanh (u - v) ^ 2) * (Real.cosh (u - v))⁻¹ := by
  rw [← covariance_congr_ae_real (gaussianSechDerivL2_ae_regular u) (gaussianSechDerivL2_ae_regular v),
    l2_covariance_eq, gaussianSechDerivL2_mean, zero_mul, sub_zero]
  exact gaussianSechDerivL2_inner u v

theorem gaussianRegularDeriv_variance (u : ℝ) :
    variance (gaussianRegularDeriv u) gaussianCoefficientMeasure = 1 := by
  rw [← covariance_self (measurable_gaussianRegularDeriv u).aemeasurable,
    gaussianRegularDeriv_covariance_deriv]
  simp

theorem gaussianRegularDeriv_standardLaw (u : ℝ) :
    HasLaw (gaussianRegularDeriv u) (gaussianReal 0 1) gaussianCoefficientMeasure := by
  refine ⟨(measurable_gaussianRegularDeriv u).aemeasurable, ?_⟩
  have h := (gaussianRegularProcess_value_derivative_joint u u).snd.isGaussian_map.eq_gaussianReal
    (gaussianCoefficientMeasure.map (gaussianRegularDeriv u))
  rw [integral_map (measurable_gaussianRegularDeriv u).aemeasurable aestronglyMeasurable_id,
    variance_map aemeasurable_id (measurable_gaussianRegularDeriv u).aemeasurable] at h
  simpa only [id_eq, Function.id_comp, gaussianRegularDeriv_mean, gaussianRegularDeriv_variance,
    Real.toNNReal_one] using h

theorem gaussianRegularProcess_value_deriv_independent (u : ℝ) :
    IndepFun (gaussianRegularProcess u) (gaussianRegularDeriv u) gaussianCoefficientMeasure := by
  apply (gaussianRegularProcess_value_derivative_joint u u).indepFun_of_covariance_eq_zero
  rw [covariance_comm, gaussianRegularDeriv_covariance_value]
  simp

end KacLimitSet2611
