import KacLimitSet2611.GaussianOneSiteRegression
import KacLimitSet2611.GaussianScalarTilt

/-! Sign products with deterministic shifts and their derivative along the
covariance direction of a single Gaussian observation. -/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

namespace KacLimitSet2611

variable {ι : Type*} [Fintype ι]

noncomputable def shiftedGaussianSignProduct (v d : ι → ℝ) (ω : ℕ → ℝ) : ℝ :=
  ∏ i, Real.sign (gaussianRegularProcess (v i) ω + d i)

theorem measurable_shiftedGaussianSignProduct (v d : ι → ℝ) :
    Measurable (shiftedGaussianSignProduct v d) :=
  Finset.measurable_prod _ (fun i _ => measurable_realSign.comp
    ((measurable_gaussianRegularProcess (v i)).add measurable_const))

theorem abs_shiftedGaussianSignProduct_le_one (v d : ι → ℝ) (ω : ℕ → ℝ) :
    |shiftedGaussianSignProduct v d ω| ≤ 1 :=
  abs_prod_realSign_le_one _ _

theorem integrable_shiftedGaussianSignProduct (v d : ι → ℝ) :
    Integrable (shiftedGaussianSignProduct v d) gaussianCoefficientMeasure := by
  refine (integrable_const (1 : ℝ)).mono' (measurable_shiftedGaussianSignProduct v d).aestronglyMeasurable ?_
  exact Eventually.of_forall (fun ω => by
    simpa only [Real.norm_eq_abs] using abs_shiftedGaussianSignProduct_le_one v d ω)

noncomputable def shiftedGaussianSignMoment (v d : ι → ℝ) : ℝ :=
  ∫ ω, shiftedGaussianSignProduct v d ω ∂gaussianCoefficientMeasure

theorem shiftedGaussianSignMoment_covariance_shift (a s : ℝ) (v : ι → ℝ) :
    shiftedGaussianSignMoment v (fun i => s*sechCovariance (v i) a) =
      ∫ ω, Real.exp (s*gaussianRegularProcess a ω-s^2/2) *
        shiftedGaussianSignProduct v 0 ω ∂gaussianCoefficientMeasure := by
  let P := (gaussianReal 0 1).prod gaussianCoefficientMeasure
  let J (p : ℝ × (ℕ → ℝ)) :=
    ∏ i, Real.sign (gaussianOneSiteReconstruction a p (v i))
  have hJ : Measurable J := Finset.measurable_prod _ (fun i _ =>
    measurable_realSign.comp ((measurable_pi_apply (v i)).comp (measurable_gaussianOneSiteReconstruction a)))
  have hl : shiftedGaussianSignMoment v (fun i => s*sechCovariance (v i) a) =
      ∫ p, J (p.1+s,p.2) ∂P := by
    let F (f : ℝ → ℝ) := ∏ i, Real.sign (f (v i)+s*sechCovariance (v i) a)
    have hm : Measurable F := Finset.measurable_prod _ (fun i _ => measurable_realSign.comp
      ((measurable_pi_apply (v i)).add measurable_const))
    change (∫ ω, F (fun t => gaussianRegularProcess t ω) ∂gaussianCoefficientMeasure) = _
    rw [integral_gaussianPath_eq_oneSite_reconstruction a hm]
    apply integral_congr_ae
    filter_upwards with p
    dsimp only [F, J]
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    simp only [gaussianOneSiteReconstruction]
    ring
  have hr : (∫ ω, Real.exp (s*gaussianRegularProcess a ω-s^2/2) *
        shiftedGaussianSignProduct v 0 ω ∂gaussianCoefficientMeasure) =
      ∫ p, Real.exp (s*p.1-s^2/2)*J p ∂P := by
    let F (f : ℝ → ℝ) := Real.exp (s*f a-s^2/2) * ∏ i, Real.sign (f (v i))
    have hm : Measurable F :=
      (((measurable_const.mul (measurable_pi_apply a)).sub measurable_const).exp).mul
        (Finset.measurable_prod _ (fun i _ => measurable_realSign.comp (measurable_pi_apply (v i))))
    simp only [shiftedGaussianSignProduct, Pi.zero_apply, add_zero]
    change (∫ ω, F (fun t => gaussianRegularProcess t ω) ∂gaussianCoefficientMeasure) = _
    rw [integral_gaussianPath_eq_oneSite_reconstruction a hm]
    simp only [F, J, P, gaussianOneSiteReconstruction_at_site]
  have hlint : Integrable (fun p : ℝ × (ℕ → ℝ) => J (p.1+s,p.2)) P := by
    apply (integrable_const (1 : ℝ)).mono'
      (hJ.comp ((measurable_fst.add measurable_const).prodMk measurable_snd)).aestronglyMeasurable
    filter_upwards with p
    rw [Real.norm_eq_abs]
    exact abs_prod_realSign_le_one _ _
  have hwt : Integrable (fun p : ℝ × (ℕ → ℝ) => Real.exp (s*p.1-s^2/2)) P := by
    have h := ((integrable_exp_mul_gaussianReal (μ := 0) (v := 1) s).comp_fst
      gaussianCoefficientMeasure).mul_const (Real.exp (-s^2/2))
    simpa only [Function.comp_apply, ← Real.exp_add, neg_div, ← sub_eq_add_neg] using h
  have hrint : Integrable (fun p : ℝ × (ℕ → ℝ) => Real.exp (s*p.1-s^2/2)*J p) P := by
    apply hwt.mono' ((((measurable_const.mul measurable_fst).sub measurable_const).exp).mul hJ).aestronglyMeasurable
    filter_upwards with p
    rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_nonneg (Real.exp_nonneg _)]
    have hn : ‖J p‖ ≤ 1 := by
      rw [Real.norm_eq_abs]
      exact abs_prod_realSign_le_one _ _
    exact mul_le_of_le_one_right (Real.exp_nonneg _) hn
  rw [hl, hr, integral_prod_symm _ hlint, integral_prod_symm _ hrint]
  exact integral_congr_ae (Eventually.of_forall (fun ω => integral_standardGaussian_translate s
    (fun z => J (z,ω))))

theorem hasDerivAt_shiftedGaussianSignMoment_covariance (a : ℝ) (v : ι → ℝ) :
    HasDerivAt (fun s => shiftedGaussianSignMoment v (fun i => s*sechCovariance (v i) a))
      (∫ ω, gaussianRegularProcess a ω * shiftedGaussianSignProduct v 0 ω
        ∂gaussianCoefficientMeasure) 0 := by
  simp_rw [shiftedGaussianSignMoment_covariance_shift]
  exact hasDerivAt_integral_gaussian_tilt (gaussianRegularProcess_standardLaw a)
    (measurable_shiftedGaussianSignProduct v 0) (fun ω => by
      simpa only [Real.norm_eq_abs] using abs_shiftedGaussianSignProduct_le_one v 0 ω)

end KacLimitSet2611
