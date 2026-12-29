import KacLimitSet2611.CenteredGaussianDensity
import KacLimitSet2611.GaussianVectorCovariance
import KacLimitSet2611.GaussianIncrementJet

/-! The density sliced in the sign-change limit is that of the actual value/derivative vector. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KacLimitSet2611

theorem gaussianPathJet_map_eq_centeredGaussianPDF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (hu : Function.Injective u) :
    gaussianCoefficientMeasure.map (fun (ω : ℕ → ℝ) (i : ι ⊕ ι) => gaussianJet (Sum.map u u i) ω) =
      (volume : Measure ((ι ⊕ ι) → ℝ)).withDensity
        (fun x => ENNReal.ofReal (centeredGaussianPDF (gaussianPathJetCovariance u) x)) := by
  let X : (ι ⊕ ι) → (ℕ → ℝ) → ℝ := fun i => gaussianJet (Sum.map u u i)
  have hmean (i : ι ⊕ ι) : (∫ ω, X i ω ∂gaussianCoefficientMeasure) = 0 := by
    cases i with
    | inl i =>
      exact (integral_congr_ae (gaussianSechL2_ae_regular (u i))).symm.trans (gaussianSechProcess_mean (u i))
    | inr i => exact gaussianRegularDeriv_mean (u i)
  have hcov (i j : ι ⊕ ι) :
      covariance (X i) (X j) gaussianCoefficientMeasure = gaussianPathJetCovariance u i j := by
    have hi : gaussianJetL2 (Sum.map u u i) =ᵐ[gaussianCoefficientMeasure] X i :=
      gaussianJetL2_ae (Sum.map u u i)
    have hj : gaussianJetL2 (Sum.map u u j) =ᵐ[gaussianCoefficientMeasure] X j :=
      gaussianJetL2_ae (Sum.map u u j)
    rw [← covariance_congr_ae_real hi hj, l2_covariance_eq, integral_congr_ae hi, hmean, zero_mul, sub_zero]
    rfl
  have hC := gaussianPathJetCovariance_posDef u hu
  exact (gaussian_centered_vector_map_eq_multivariate (gaussianJet_finiteJoint (Sum.map u u))
    hmean hC.posSemidef hcov).trans (multivariateGaussian_zero_map_eq_centeredGaussianPDF hC)

end KacLimitSet2611
