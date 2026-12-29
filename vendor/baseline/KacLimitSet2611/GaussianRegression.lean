import KacLimitSet2611.SechRegressionL2
import KacLimitSet2611.GaussianDerivCovariance

/-! Regression residuals of the actual Gaussian field. The full residual
process is independent of the finite vector of observations used to form it. -/

open MeasureTheory ProbabilityTheory Set Finset
open scoped RealInnerProductSpace

namespace KacLimitSet2611

noncomputable def gaussianRegression (s : List ℝ) (u : ℝ) (ω : ℕ → ℝ) : ℝ :=
  sechRegressionResidual s (fun v => gaussianRegularProcess v ω) u

theorem gaussianRegression_cons (a : ℝ) (s : List ℝ) (u : ℝ) (ω : ℕ → ℝ) :
    gaussianRegression (a :: s) u ω = gaussianRegression s u ω -
      sechRegressionCoefficient s a u * gaussianRegression s a ω := rfl

theorem measurable_gaussianRegression (s : List ℝ) (u : ℝ) :
    Measurable (gaussianRegression s u) := by
  induction s generalizing u with
  | nil => exact measurable_gaussianRegularProcess u
  | cons a s ih =>
    exact (ih u).sub (measurable_const.mul (ih a))

theorem gaussianRegressionL2_ae (s : List ℝ) (u : ℝ) :
    gaussianRegressionL2 s u =ᵐ[gaussianCoefficientMeasure] gaussianRegression s u := by
  induction s generalizing u with
  | nil => exact gaussianSechL2_ae_regular u
  | cons a s ih =>
    filter_upwards [Lp.coeFn_sub (gaussianRegressionL2 s u)
        (sechRegressionCoefficient s a u • gaussianRegressionL2 s a),
        Lp.coeFn_smul (sechRegressionCoefficient s a u) (gaussianRegressionL2 s a), ih u, ih a]
      with ω hsub hsm hu ha
    rw [gaussianRegressionL2_cons, gaussianRegression_cons, hsub, Pi.sub_apply, hsm,
      Pi.smul_apply, smul_eq_mul, hu, ha]

theorem gaussianRegressionL2_mean (s : List ℝ) (u : ℝ) :
    (∫ ω, gaussianRegressionL2 s u ω ∂gaussianCoefficientMeasure) = 0 := by
  induction s generalizing u with
  | nil => exact gaussianSechProcess_mean u
  | cons a s ih =>
    rw [l2_integral_eq_inner_one, gaussianRegressionL2_cons, inner_sub_right, real_inner_smul_right,
      ← l2_integral_eq_inner_one (gaussianRegressionL2 s u),
      ← l2_integral_eq_inner_one (gaussianRegressionL2 s a), ih u, ih a, mul_zero, sub_zero]

theorem gaussianRegression_mean (s : List ℝ) (u : ℝ) :
    (∫ ω, gaussianRegression s u ω ∂gaussianCoefficientMeasure) = 0 :=
  (integral_congr_ae (gaussianRegressionL2_ae s u)).symm.trans (gaussianRegressionL2_mean s u)

theorem gaussianRegularProcess_covariance (u v : ℝ) :
    covariance (gaussianRegularProcess u) (gaussianRegularProcess v) gaussianCoefficientMeasure =
      sechCovariance u v := by
  rw [← covariance_congr_ae_real (gaussianSechL2_ae_regular u) (gaussianSechL2_ae_regular v)]
  exact gaussianSechProcess_covariance u v

theorem gaussianRegression_covariance (s : List ℝ) (hs : s.Nodup) (u v : ℝ) :
    covariance (gaussianRegression s u) (gaussianRegression s v) gaussianCoefficientMeasure =
      sechRegressionFactor s u * sechRegressionFactor s v * sechCovariance u v := by
  rw [← covariance_congr_ae_real (gaussianRegressionL2_ae s u) (gaussianRegressionL2_ae s v),
    l2_covariance_eq, gaussianRegressionL2_mean, zero_mul, sub_zero]
  exact gaussianRegressionL2_inner s hs u v

theorem gaussianRegression_covariance_observation (s : List ℝ) (hs : s.Nodup) (u v : ℝ)
    (hv : v ∈ s) :
    covariance (gaussianRegression s u) (gaussianRegularProcess v) gaussianCoefficientMeasure = 0 := by
  rw [← covariance_congr_ae_real (gaussianRegressionL2_ae s u) (gaussianSechL2_ae_regular v),
    l2_covariance_eq, gaussianRegressionL2_mean, zero_mul, sub_zero]
  exact gaussianRegressionL2_inner_observation s hs u v hv

theorem sechRegressionResidual_linearMap (s : List ℝ) (I : Finset ℝ)
    (hs : ∀ a ∈ s, a ∈ I) (u : ℝ) (hu : u ∈ I) :
    ∃ L : (I → ℝ) →L[ℝ] ℝ, ∀ F : ℝ → ℝ,
      sechRegressionResidual s F u = L (fun i => F i.val) := by
  induction s generalizing u with
  | nil => exact ⟨ContinuousLinearMap.proj (R := ℝ) ⟨u,hu⟩, fun _ => rfl⟩
  | cons a s ih =>
    have ht : ∀ v ∈ s, v ∈ I := fun v hv => hs v (List.mem_cons.mpr (Or.inr hv))
    obtain ⟨Lu,hLu⟩ := ih ht u hu
    obtain ⟨La,hLa⟩ := ih ht a (hs a (List.mem_cons.mpr (Or.inl rfl)))
    refine ⟨Lu - sechRegressionCoefficient s a u • La, ?_⟩
    intro F
    rw [sechRegressionResidual_cons, hLu F, hLa F]
    rfl

theorem gaussianRegression_joint_isGaussian (s : List ℝ) :
    IsGaussianProcess
      (Sum.elim (gaussianRegression s) (fun v : {v : ℝ // v ∈ s} => gaussianRegularProcess v.val))
      gaussianCoefficientMeasure := by
  classical
  apply gaussianRegularProcess_isGaussian.of_isGaussianProcess
  rintro (u | v)
  · let I := insert u s.toFinset
    have hu : u ∈ I := mem_insert_self u _
    have hs : ∀ a ∈ s, a ∈ I := fun a ha => mem_insert_of_mem (List.mem_toFinset.mpr ha)
    obtain ⟨L,hL⟩ := sechRegressionResidual_linearMap s I hs u hu
    exact ⟨I,L,fun ω => hL (fun t => gaussianRegularProcess t ω)⟩
  · exact ⟨{v.val}, ContinuousLinearMap.proj (R := ℝ) (⟨v.val, by simp⟩ :
      ({v.val} : Finset ℝ)), fun _ => rfl⟩

theorem gaussianRegression_isGaussian (s : List ℝ) :
    IsGaussianProcess (gaussianRegression s) gaussianCoefficientMeasure :=
  (gaussianRegression_joint_isGaussian s).comp_right Sum.inl

theorem gaussianRegression_independent_observations (s : List ℝ) (hs : s.Nodup) :
    IndepFun (fun ω u => gaussianRegression s u ω)
      (fun ω (v : {v : ℝ // v ∈ s}) => gaussianRegularProcess v.val ω) gaussianCoefficientMeasure :=
  (gaussianRegression_joint_isGaussian s).indepFun_of_covariance_eq_zero
    (fun u => (measurable_gaussianRegression s u).aemeasurable)
    (fun v => (measurable_gaussianRegularProcess v.val).aemeasurable)
    (fun u v => gaussianRegression_covariance_observation s hs u v.val v.property)

end KacLimitSet2611
