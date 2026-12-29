import KacSecondMomentLimitSet.GaussianFiniteSamples
import KacSecondMomentLimitSet.GaussianRationalPathLaw
import KacLimitSet2611.PressureKernel

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter KacLimitSet2611
open scoped Topology

namespace KacSecondMomentLimitSet

noncomputable def gaussianFiniteSampleMeasure {ι : Type*} [Fintype ι] (u : ι → ℝ) : Measure (ι → ℝ) :=
  gaussianCoefficientMeasure.map (fun g i => gaussianRegularProcess (u i) g)

instance gaussianFiniteSampleMeasure_isGaussian {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    IsGaussian (gaussianFiniteSampleMeasure u) := (gaussian_finite_samples_hasGaussianLaw u).isGaussian_map

theorem gaussian_translated_finite_samples_preserving {ι : Type*} [Fintype ι] (u : ι → ℝ) (c : ℝ) :
    MeasurePreserving (fun g i => gaussianRegularProcess (u i+c) g) gaussianCoefficientMeasure (gaussianFiniteSampleMeasure u) := by
  refine ⟨measurable_gaussian_finite_samples _,?_⟩
  apply gaussian_finite_map_eq_of_mean_covariance (gaussian_finite_samples_hasGaussianLaw (fun i => u i+c))
    (gaussian_finite_samples_hasGaussianLaw u)
  · intro i
    rw [gaussianRegularProcess_mean,gaussianRegularProcess_mean]
  · intro i j
    simp only [gaussianRegularProcess_covariance,sechCovariance,add_sub_add_right_eq_sub]

theorem gaussian_reflected_finite_samples_preserving {ι : Type*} [Fintype ι] (u : ι → ℝ) (c : ℝ) :
    MeasurePreserving (fun g i => gaussianRegularProcess (c-u i) g) gaussianCoefficientMeasure (gaussianFiniteSampleMeasure u) := by
  refine ⟨measurable_gaussian_finite_samples _,?_⟩
  apply gaussian_finite_map_eq_of_mean_covariance (gaussian_finite_samples_hasGaussianLaw (fun i => c-u i))
    (gaussian_finite_samples_hasGaussianLaw u)
  · intro i
    rw [gaussianRegularProcess_mean,gaussianRegularProcess_mean]
  · intro i j
    simp only [gaussianRegularProcess_covariance,sechCovariance]
    rw [show (c-u i)-(c-u j) = -(u i-u j) by ring,Real.cosh_neg]

theorem gaussian_spatial_cross_covariance_tendsto_zero {b : ℕ → ℝ}
    (hb : Tendsto b atTop atTop) (u v : ℝ) :
    Tendsto (fun n => covariance (gaussianRegularProcess (u+b n))
      (gaussianRegularProcess (-b n-v)) gaussianCoefficientMeasure) atTop (𝓝 0) := by
  have hArg : Tendsto (fun n => u+v+2*b n) atTop atTop :=
    tendsto_atTop_add_const_left _ (u+v) (hb.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hExp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hArg
  have hId (n : ℕ) : covariance (gaussianRegularProcess (u+b n))
      (gaussianRegularProcess (-b n-v)) gaussianCoefficientMeasure = (Real.cosh (u+v+2*b n))⁻¹ := by
    rw [gaussianRegularProcess_covariance,sechCovariance,show (u+b n)-(-b n-v) = u+v+2*b n by ring]
  simp only [hId]
  apply squeeze_zero (fun n => (inv_pos.mpr (Real.cosh_pos _)).le) (fun n => ?_)
    (by simpa only [mul_zero] using hExp.const_mul 2)
  exact (inv_cosh_le_exp_abs _).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [le_abs_self (u+v+2*b n)])) (by norm_num))

theorem gaussian_rational_path_cylinder_probability (S : Finset ℚ) (A : Set (S → ℝ)) (hA : MeasurableSet A) :
    gaussianRationalPathMeasure.real (MeasureTheory.cylinder S A) =
      (gaussianFiniteSampleMeasure (fun q : S => (q.val : ℝ))).real A := by
  rw [gaussianRationalPathMeasure,map_measureReal_apply measurable_gaussianRationalPath hA.cylinder,
    gaussianFiniteSampleMeasure,map_measureReal_apply (measurable_gaussian_finite_samples _) hA]
  rfl

end KacSecondMomentLimitSet
