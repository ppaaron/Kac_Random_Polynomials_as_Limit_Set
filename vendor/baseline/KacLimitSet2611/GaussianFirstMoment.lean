import KacLimitSet2611.GaussianHammersleyMoments

/-! Exact one-point intensity and mean of the actual distinct zero count. -/

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators NNReal

namespace KacLimitSet2611

private theorem integral_abs_gaussian_kernel :
    (∫ x : ℝ, |x| * Real.exp (-(1 / 2 : ℝ) * x^2)) = 2 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1/2)
    (by norm_num) (by norm_num) (by norm_num)
  have hhalf : (∫ x in Ioi (0 : ℝ), x * Real.exp (-(1 / 2 : ℝ) * x^2)) = 1 := by
    norm_num [Real.rpow_one, Real.rpow_two, Real.rpow_neg_one, Real.Gamma_one] at h
    simpa only [neg_mul] using h
  calc
    _ = ∫ x : ℝ, |x| * Real.exp (-(1 / 2 : ℝ) * |x|^(2 : ℕ)) := by simp only [sq_abs]
    _ = 2 * ∫ x in Ioi (0 : ℝ), x * Real.exp (-(1 / 2 : ℝ) * x^2) :=
      integral_comp_abs (f := fun x : ℝ => x * Real.exp (-(1 / 2 : ℝ) * x^(2 : ℕ)))
    _ = _ := by rw [hhalf, mul_one]

theorem integral_abs_standardGaussian :
    (∫ x : ℝ, |x| ∂gaussianReal 0 1) = 2 * (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  have hp (x : ℝ) : gaussianPDFReal 0 1 x • |x| =
      (Real.sqrt (2 * Real.pi))⁻¹ * (|x| * Real.exp (-(1 / 2 : ℝ) * x^2)) := by
    have he : -(x^2)/2 = -(1 / 2 : ℝ) * x^2 := by ring
    norm_num [gaussianPDFReal, he, smul_eq_mul]
    ring
  simp_rw [hp]
  rw [integral_const_mul, integral_abs_gaussian_kernel, mul_comm]

theorem gaussianHammersleyIntensity_order_one (u : Fin 1 → ℝ) :
    gaussianHammersleyIntensity u = Real.pi⁻¹ := by
  have hd : (sechCovarianceMatrix u).det = 1 := by
    rw [sechCovarianceMatrix_det_pair_product, Fin.prod_univ_one]
    have hfilter : (Finset.univ.filter (fun j : Fin 1 => 0 < j)) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro j _
      have hj : j = 0 := Subsingleton.elim _ _
      simp [hj]
    rw [hfilter, Finset.prod_empty]
  have hm : gaussianValueAbsProductMoment u = 2 * (Real.sqrt (2 * Real.pi))⁻¹ := by
    simp only [gaussianValueAbsProductMoment, Fin.prod_univ_one]
    have hlaw := gaussianRegularProcess_standardLaw (u 0)
    rw [← integral_map hlaw.aemeasurable continuous_abs.aestronglyMeasurable, hlaw.map_eq]
    exact integral_abs_standardGaussian
  rw [gaussianHammersleyIntensity, hd, Real.sqrt_one, pow_one, mul_one, hm]
  calc
    _ = 2 * ((Real.sqrt (2 * Real.pi))^2)⁻¹ := by rw [← inv_pow]; ring
    _ = _ := by
      rw [Real.sq_sqrt (by positivity)]
      field_simp [Real.pi_ne_zero]

theorem integral_gaussianZeroCount_eq_length_div_pi {L : ℝ} (hL : 0 < L) :
    (∫ ω, gaussianZeroCount L ω ∂gaussianCoefficientMeasure) = L / Real.pi := by
  have hvol : (volume : Measure (Fin 1 → ℝ)).real (Icc (0 : Fin 1 → ℝ) (fun _ => L)) = L := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal
      (show (0 : Fin 1 → ℝ) ≤ (fun _ => L) from fun _ => hL.le)]
    simp
  simpa only [Nat.descFactorial_one, gaussianHammersleyIntensity_order_one, setIntegral_const,
    smul_eq_mul, hvol, gaussianZeroCount, div_eq_mul_inv] using
    gaussian_factorialMoment_eq_hammersleyIntensity hL 1

theorem integral_gaussianPowerSeriesZeroCount_eq_length_div_pi {L : ℝ} (hL : 0 < L) :
    (∫ ω, ({x | x ∈ Icc 0 (Real.tanh L) ∧ gaussianPowerSeries ω x = 0}.ncard : ℝ)
      ∂gaussianCoefficientMeasure) = L / Real.pi := by
  refine (integral_congr_ae ?_).trans (integral_gaussianZeroCount_eq_length_div_pi hL)
  filter_upwards [gaussianIntervalZeroCount_ae_powerSeries] with ω he
  simp only [gaussianZeroCount, he 0 L, Real.tanh_zero]

end KacLimitSet2611
