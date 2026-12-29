import KacSecondMomentLimitSet.SeparatedGaussianSmallBoxes
import KacFiniteMomentLimitSet.PrincipalCoercivity

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Matrix Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators RealInnerProductSpace

namespace KacSecondMomentLimitSet

theorem gaussian_fixed_separated_values_small_box {m : ℕ} (u : Fin m → ℝ)
    (hSep : ∀ i j, 32 * |(i.val : ℝ) - (j.val : ℝ)| ≤ |u i - u j|)
    {ε : ℝ} (hε : 0 ≤ ε) :
    gaussianCoefficientMeasure.real {sample | ∀ i, |gaussianRegularProcess (u i) sample| ≤ ε} ≤
      (4 * ε) ^ m := by
  classical
  have hHermitian := Matrix.isHermitian_gram ℝ
    (fun p : Fin m × Bool => gaussianJetL2 (if p.2 = true then Sum.inr (u p.1) else Sum.inl (u p.1)))
  have hRow (p : Fin m × Bool) :
      (∑ q, |separatedJetCovariance u p q - (if p = q then 1 else 0)|) ≤ 1 / 2 := by
    simpa only [show (16 : ℝ) / 32 = 1 / 2 by norm_num] using
      separatedJetCovariance_row_bound u (by norm_num : (0 : ℝ) < 32) hSep p
  have hLowerFull := real_hermitian_near_identity_quadratic_lower hHermitian (1 / 2) hRow
  norm_num only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hLowerFull
  let e (i : Fin m) : Fin m × Bool := (i, false)
  have he : Function.Injective e := fun i j h => congrArg Prod.fst h
  have hMatrix : (separatedJetCovariance u).submatrix e e = sechCovarianceMatrix u := by
    ext i j
    exact gaussianSechL2_inner (u i) (u j)
  have hLower := real_hermitian_principal_quadratic_lower hHermitian hLowerFull e he
  change ∀ v : Fin m → ℝ, (1 / 2) * (∑ i, v i ^ 2) ≤
    v ⬝ᵥ ((separatedJetCovariance u).submatrix e e *ᵥ v) at hLower
  rw [hMatrix] at hLower
  have hSmallHermitian : (sechCovarianceMatrix u).IsHermitian := by
    rw [← hMatrix]
    exact hHermitian.submatrix e
  have hC := real_matrix_posDef_of_quadratic_lower hSmallHermitian (by norm_num : (0 : ℝ) < 1 / 2) hLower
  have hDet : (1 / 2 : ℝ) ^ m ≤ (sechCovarianceMatrix u).det := by
    simpa only [Fintype.card_fin] using real_hermitian_determinant_lower_of_quadratic hSmallHermitian
      (by norm_num : (0 : ℝ) ≤ 1 / 2) hLower
  let F (sample : ℕ → ℝ) (i : Fin m) := gaussianRegularProcess (u i) sample
  have hF : Measurable F := measurable_pi_lambda _ (fun i => measurable_gaussianRegularProcess (u i))
  have hLaw := (gaussian_centered_vector_map_eq_multivariate (gaussianRegularValues_hasGaussianLaw u)
    (fun i => gaussianRegularProcess_mean (u i)) hC.posSemidef
    (fun i j => gaussianRegularProcess_covariance (u i) (u j))).trans
      (multivariateGaussian_zero_map_eq_centeredGaussianPDF hC)
  have hDet' : ((1 / 2 : ℝ) ^ m) ^ 2 ≤ (sechCovarianceMatrix u).det := by
    rw [← pow_mul]
    exact (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (show m ≤ m * 2 by omega)).trans hDet
  have hh := measureReal_small_box_of_centeredGaussianPDF hF hC hLaw
    (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ m) hDet' hε
  refine hh.trans_eq ?_
  rw [Fintype.card_fin, ← inv_pow, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, ← mul_pow]
  congr 1
  ring

end KacSecondMomentLimitSet
