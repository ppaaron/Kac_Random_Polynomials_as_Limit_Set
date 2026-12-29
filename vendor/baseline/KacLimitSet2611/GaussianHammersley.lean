import KacLimitSet2611.GaussianDensityBlocks
import KacLimitSet2611.GaussianRegressionJetCovariance
import KacLimitSet2611.GaussianValueMoments
import KacLimitSet2611.GaussianIntensityMeasurable
import KacLimitSet2611.GaussianVectorCovariance

/-! The real Hammersley intensity for the stationary sech Gaussian process. -/

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped BigOperators ENNReal

namespace KacLimitSet2611

theorem centeredGaussianPDF_gaussianPathJet_at_value_zero {n : ℕ} (u : Fin n → ℝ)
    (hu : Function.Injective u) (y : Fin n → ℝ) :
    centeredGaussianPDF (gaussianPathJetCovariance u) (Sum.elim (0 : Fin n → ℝ) y) =
      centeredGaussianPDF (sechCovarianceMatrix u) 0 *
        centeredGaussianPDF (gaussianRegressionDerivativeCovariance u) y := by
  obtain ⟨B,hB⟩ := gaussianPathJetCovariance_eq_regression_shear u hu
  rw [hB]
  exact centeredGaussianPDF_blockShear_at_value_zero _ _ B
    (sechCovarianceMatrix_det_pos hu) (gaussianRegressionDerivativeCovariance_posDef hu).det_pos y

theorem gaussianRegressionScaledValues_map_eq_centeredGaussianPDF {n : ℕ}
    (u : Fin n → ℝ) (hu : Function.Injective u) :
    gaussianCoefficientMeasure.map (fun ω i =>
      gaussianRegressionDerivativeScale u i * gaussianRegularProcess (u i) ω) =
      (volume : Measure (Fin n → ℝ)).withDensity (fun y =>
        ENNReal.ofReal (centeredGaussianPDF (gaussianRegressionDerivativeCovariance u) y)) := by
  let a := gaussianRegressionDerivativeScale u
  let X (i : Fin n) (ω : ℕ → ℝ) := a i * gaussianRegularProcess (u i) ω
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi (fun i => a i • ContinuousLinearMap.proj i)
  have hX : HasGaussianLaw (fun ω i => X i ω) gaussianCoefficientMeasure :=
    (gaussianRegularValues_hasGaussianLaw u).map L
  have hmean (i : Fin n) : (∫ ω, X i ω ∂gaussianCoefficientMeasure) = 0 := by
    have h0 : (∫ ω, gaussianRegularProcess (u i) ω ∂gaussianCoefficientMeasure) = 0 :=
      (integral_congr_ae (gaussianSechL2_ae_regular (u i))).symm.trans (gaussianSechProcess_mean (u i))
    dsimp only [X]
    rw [integral_const_mul, h0, mul_zero]
  have hcov (i j : Fin n) : covariance (X i) (X j) gaussianCoefficientMeasure =
      gaussianRegressionDerivativeCovariance u i j := by
    dsimp only [X]
    rw [covariance_const_mul_left, covariance_const_mul_right, gaussianRegularProcess_covariance,
      gaussianRegressionDerivativeCovariance_apply, mul_assoc]
  have hD := gaussianRegressionDerivativeCovariance_posDef hu
  exact (gaussian_centered_vector_map_eq_multivariate hX hmean hD.posSemidef hcov).trans
    (multivariateGaussian_zero_map_eq_centeredGaussianPDF hD)

theorem gaussianSignChangeIntegral_zero_eq_value_abs_product {n : ℕ} (u : Fin n → ℝ)
    (hu : Function.Injective u) :
    gaussianSignChangeIntegral (gaussianPathJetCovariance u) 0 =
      ENNReal.ofReal (centeredGaussianPDF (sechCovarianceMatrix u) 0 *
        ((sechCovarianceMatrix u).det * gaussianValueAbsProductMoment u)) := by
  let c := centeredGaussianPDF (sechCovarianceMatrix u) 0
  let p (y : Fin n → ℝ) := ENNReal.ofReal (centeredGaussianPDF (gaussianRegressionDerivativeCovariance u) y)
  let q (y : Fin n → ℝ) := ∏ i, ENNReal.ofReal |y i|
  let S (ω : ℕ → ℝ) (i : Fin n) := gaussianRegressionDerivativeScale u i * gaussianRegularProcess (u i) ω
  have hc : 0 ≤ c := centeredGaussianPDF_nonneg _ _
  have hp : Measurable p := (continuous_centeredGaussianPDF _).measurable.ennreal_ofReal
  have hq : Measurable q := Finset.measurable_prod _ (fun i _ =>
    (measurable_pi_apply i).abs.ennreal_ofReal)
  have hS : Measurable S := measurable_pi_lambda _ (fun i =>
    measurable_const.mul (measurable_gaussianRegularProcess (u i)))
  have hscaled : gaussianCoefficientMeasure.map S = volume.withDensity p :=
    gaussianRegressionScaledValues_map_eq_centeredGaussianPDF u hu
  have hprod (ω : ℕ → ℝ) :
      q (S ω) = ENNReal.ofReal (sechCovarianceMatrix u).det *
        ENNReal.ofReal (∏ i, |gaussianRegularProcess (u i) ω|) := by
    dsimp only [q, S]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => abs_nonneg _)]
    simp only [abs_mul, Finset.prod_mul_distrib]
    rw [prod_abs_gaussianRegressionDerivativeScale_eq_det hu,
      ENNReal.ofReal_mul (sechCovarianceMatrix_det_nonneg u)]
  have hvalue : Measurable (fun ω => ENNReal.ofReal (∏ i, |gaussianRegularProcess (u i) ω|)) :=
    (Finset.measurable_prod _ (fun i _ => (measurable_gaussianRegularProcess (u i)).abs)).ennreal_ofReal
  have hI : (∫⁻ ω, ENNReal.ofReal (∏ i, |gaussianRegularProcess (u i) ω|) ∂gaussianCoefficientMeasure) =
      ENNReal.ofReal (gaussianValueAbsProductMoment u) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_gaussianRegularValues_abs_product u)
      (Eventually.of_forall (fun _ => Finset.prod_nonneg (fun _ _ => abs_nonneg _)))).symm
  calc
    _ = ∫⁻ y, ENNReal.ofReal c * (p y * q y) := by
      rw [gaussianSignChangeIntegral_zero]
      apply lintegral_congr
      intro y
      change ENNReal.ofReal (centeredGaussianPDF (gaussianPathJetCovariance u)
        (Sum.elim (0 : Fin n → ℝ) y)) * q y = ENNReal.ofReal c * (p y * q y)
      rw [centeredGaussianPDF_gaussianPathJet_at_value_zero u hu y]
      change ENNReal.ofReal (c * centeredGaussianPDF (gaussianRegressionDerivativeCovariance u) y) *
        q y = ENNReal.ofReal c * (p y * q y)
      rw [ENNReal.ofReal_mul hc, mul_assoc]
    _ = ENNReal.ofReal c * ∫⁻ y, p y * q y :=
      lintegral_const_mul _ (hp.mul hq)
    _ = ENNReal.ofReal c * ∫⁻ ω, q (S ω) ∂gaussianCoefficientMeasure := by
      congr 1
      calc
        _ = ∫⁻ y, q y ∂volume.withDensity p :=
          (lintegral_withDensity_eq_lintegral_mul _ hp hq).symm
        _ = _ := by rw [← hscaled]; exact lintegral_map hq hS
    _ = _ := by
      simp_rw [hprod]
      rw [lintegral_const_mul _ hvalue, hI, ← ENNReal.ofReal_mul (sechCovarianceMatrix_det_nonneg u),
        ← ENNReal.ofReal_mul hc]

noncomputable def gaussianHammersleyIntensity {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  ((Real.sqrt (2 * Real.pi))⁻¹)^n * Real.sqrt (sechCovarianceMatrix u).det *
    gaussianValueAbsProductMoment u

theorem sechCovarianceMatrix_det_eq_zero_of_not_injective {n : ℕ} (u : Fin n → ℝ)
    (hu : ¬ Function.Injective u) : (sechCovarianceMatrix u).det = 0 := by
  obtain ⟨i,j,he,hne⟩ := Function.not_injective_iff.mp hu
  rw [sechCovarianceMatrix_det_eq_abs_scale_product]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hne.symm⟩)
  simp [he]

theorem gaussianSignChangeIntensity_eq_hammersleyIntensity {n : ℕ} (u : Fin n → ℝ) :
    gaussianSignChangeIntensity u = gaussianHammersleyIntensity u := by
  by_cases hu : Function.Injective u
  · have hd := sechCovarianceMatrix_det_pos hu
    have hz : 0 ≤ centeredGaussianPDF (sechCovarianceMatrix u) 0 *
        ((sechCovarianceMatrix u).det * gaussianValueAbsProductMoment u) :=
      mul_nonneg (centeredGaussianPDF_nonneg _ _) (mul_nonneg hd.le (gaussianValueAbsProductMoment_nonneg u))
    have hs : (Real.sqrt (sechCovarianceMatrix u).det)⁻¹ * (sechCovarianceMatrix u).det =
        Real.sqrt (sechCovarianceMatrix u).det := by
      calc
        _ = (Real.sqrt (sechCovarianceMatrix u).det)⁻¹ *
              (Real.sqrt (sechCovarianceMatrix u).det * Real.sqrt (sechCovarianceMatrix u).det) :=
          congrArg _ (Real.mul_self_sqrt hd.le).symm
        _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hd).ne', one_mul]
    rw [gaussianSignChangeIntensity, gaussianSignChangeIntegral_zero_eq_value_abs_product u hu,
      ENNReal.toReal_ofReal hz, centeredGaussianPDF_at_zero, Fintype.card_fin, gaussianHammersleyIntensity]
    calc
      _ = ((Real.sqrt (2 * Real.pi))⁻¹)^n *
          ((Real.sqrt (sechCovarianceMatrix u).det)⁻¹ * (sechCovarianceMatrix u).det) *
          gaussianValueAbsProductMoment u := by ring
      _ = _ := by rw [hs]
  · rw [gaussianSignChangeIntensity_eq_zero_of_not_injective u hu]
    simp [gaussianHammersleyIntensity, sechCovarianceMatrix_det_eq_zero_of_not_injective u hu]

end KacLimitSet2611
